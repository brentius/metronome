"""Black-box tests of the resident UART/Manchester learner (transcribe/fw_auto_learn.py).

The waveform generators and pin decoders below are written from the protocol
definitions, not from the firmware: the decoders sample O8 at the *peer's*
nominal rate and never read the learned values. Every run starts from random
DATA SRAM and program memory, loads the image as the host would, then drives
P5 only. Each case asserts that no fault flag is raised.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
from random import Random

import pytest

from harness import load
from metronome2 import Chip
from metronome2_tools.asm import assemble_text
from metronome2_tools.check import check

from transcribe.fw_auto_learn import (E_COUNT, E_FAST, E_GLITCH, E_IDLE, E_PATTERN, E_SLOW, QUIET, REARM_GAP,
                                      RESULT, STATUS_MAN, STATUS_MAN_INV, STATUS_UART, count_insns, source)

PIN = 5
LEAD = 300
EVIDENCE = os.environ.get("AUTO_LEARN_EVIDENCE")       # optional JSON-lines file for the report


# ----------------------------------------------------------------------------- peer waveforms (P5)
def cells_to_wire(levels, unit, idle, shifts=None, lead=LEAD):
    """Levels held for `unit` clocks each (fractional units rounded per edge); shifts move individual cell edges."""
    shifts = shifts or {}
    cuts = [lead + round(i * unit) + shifts.get(i, 0) for i in range(len(levels) + 1)]
    wire = [idle] * cuts[0]
    for level, (a, b) in zip(levels, zip(cuts, cuts[1:])):
        wire += [level] * (b - a)
    return wire


def uart_levels(byte, stop=1, idle=1):
    bits = [0] + [(byte >> i) & 1 for i in range(8)] + [stop]
    return [b ^ (1 - idle) for b in bits]


def manchester_levels(byte, inverted):
    return [level ^ inverted for i in range(8) for level in (((byte >> (7 - i)) & 1), 1 - ((byte >> (7 - i)) & 1))]


def uart_wire(period, byte=0x55, shifts=None, stop=1, lead=LEAD):
    return cells_to_wire(uart_levels(byte, stop), period, 1, shifts, lead) + idle(1, 10)


def manchester_wire(half, inverted, byte=0x96, shifts=None, lead=LEAD):
    return cells_to_wire(manchester_levels(byte, inverted), half, inverted, shifts, lead) + idle(inverted, 10)


def idle(level, n):
    return [level] * n


def edges_of(wire):
    return [i for i in range(1, len(wire)) if wire[i] != wire[i - 1]]


# ----------------------------------------------------------------------------- independent decoders (O8 = uo[2], O9 = uo[3])
def o8(pins):
    return [(p >> 2) & 1 for p in pins]


def o9(pins):
    return [(p >> 3) & 1 for p in pins]


def transitions(levels):
    return [i for i in range(1, len(levels)) if levels[i] != levels[i - 1]]


def decode_uart(pins, period, start_after=0):
    """8N1 at the peer's nominal period: first falling edge after O8 went high, mid-bit samples."""
    tx, active = o8(pins), o9(pins)
    rise = tx.index(1, start_after)
    start = tx.index(0, rise)
    bits = [tx[start + round((k + 0.5) * period)] for k in range(10)]
    assert bits[0] == 0 and bits[9] == 1, f"framing {bits}"
    frame = [i for i in range(start, len(active)) if active[i]]
    assert frame and frame[0] == start, "O9 must rise with the start bit"
    end = next(i for i in range(start, len(active)) if not active[i])
    assert abs((end - start) - 10 * period) <= 10, (end - start, period)
    return sum(b << i for i, b in enumerate(bits[1:9])), end


def decode_manchester(pins, half, start_after=0):
    """(bit, complement) half-cells MSB first while O9 is high; returns (byte as seen on the wire, end index)."""
    tx, active = o8(pins), o9(pins)
    begin = active.index(1, start_after)
    end = active.index(0, begin)
    assert abs((end - begin) - 16 * half) <= 6, (end - begin, half)
    value = 0
    for i in range(8):
        first = tx[begin + round((2 * i + 0.5) * half)]
        second = tx[begin + round((2 * i + 1.5) * half)]
        assert first != second, f"cell {i} has no mid-cell transition"
        value = (value << 1) | first
    return value, end


# ----------------------------------------------------------------------------- model runner
def run_chip(stimulus, reply, seed, tail=6000):
    program = assemble_text(source(reply))
    report = check(program)
    assert report.errors == []
    chip = Chip()
    rng = Random(seed)
    chip.mem.data[:] = rng.randbytes(len(chip.mem.data))
    for core in chip.cores:
        core.prog[:] = [rng.getrandbits(64) for _ in core.prog]
    for _ in range(4):
        chip.step(2, stimulus[0] << PIN)
    load(chip, program)
    wire = stimulus + [stimulus[-1]] * tail
    pins, reports, rearm = [], [], []
    armed = chip.lines[1].ARM
    for t, level in enumerate(wire):
        pins.append(chip.step(2, level << PIN)[0])
        if chip.host.OUTV:
            reports.append((t, chip.host.OUTB))
            chip.host.OUTV = 0          # model-side observation only: the host reads and clears the mailbox
        if chip.lines[1].ARM and not armed:
            rearm.append(t)
        armed = chip.lines[1].ARM
    assert not any(line.TAPMISS for line in chip.lines)
    assert not any(thread.LATE or thread.OVR for thread in chip.threads)
    assert not any(stream.STARVED for stream in chip.mem.streams)
    assert not (chip.ctrl.CWOVR or chip.ctrl.CONFLICT or chip.ctrl.MEMHAZ or chip.contract_violations)
    if EVIDENCE:
        with open(EVIDENCE, "a", encoding="utf-8") as f:
            f.write(json.dumps({"seed": seed, "cycles": len(wire), "reports": reports,
                                "result": list(chip.mem.data[RESULT:RESULT + 8])}) + "\n")
    return chip, pins, reports, rearm


def result(chip):
    data = chip.mem.data[RESULT:RESULT + 8]
    return {"status": data[0], "mod": data[1] | data[2] << 8, "unit": data[3], "rejects": data[6], "replies": data[7]}


def assert_silent(pins, upto=None):
    levels = pins[:upto]
    assert not transitions(o8(levels)) and not transitions(o9(levels)), "O8/O9 must stay silent"
    assert not any(o8(levels)) and not any(o9(levels))


# ----------------------------------------------------------------------------- static properties
def test_image_fits_and_checks():
    text = source(0xA5)
    counts = count_insns(text)
    assert counts[0] <= 256 and counts[1] <= 256
    report = check(assemble_text(text))
    assert report.errors == []


def test_reply_must_be_a_byte():
    with pytest.raises(ValueError):
        source(256)


# ----------------------------------------------------------------------------- valid training: learn and reply
UART_CASES = [  # (clocks per bit, edge shifts, reply)
    (24, {}, 0x2D),
    (40, {3: 2, 6: -2}, 0xA5),
    (52.5, {1: 1, 5: -1, 9: 2}, 0x00),
    (100, {2: -2, 4: 2, 8: -2}, 0xFF),
    (180.3, {1: 2, 7: -2}, 0x81),
    (231, {0: -2, 3: 2}, 0x5A),
]
MAN_CASES = [  # (clocks per half-cell, inverted, edge shifts, reply)
    (20, 0, {}, 0x2D),
    (32.5, 0, {0: 2, 1: -2, 3: 2, 4: -2, 13: 2, 16: -2}, 0x3C),
    (61, 0, {5: 2, 10: -2}, 0xFF),
    (116, 0, {1: 2, 13: -2}, 0x01),
    (49.5, 1, {1: 1, 3: -2, 7: 2, 9: -1}, 0x2D),
    (75.25, 1, {2: 2, 12: -2}, 0x00),
    (110, 1, {}, 0xC3),
]


@pytest.mark.parametrize("period,shifts,reply", UART_CASES)
def test_learns_uart_and_replies(period, shifts, reply):
    wire = uart_wire(period, shifts=shifts)
    edges = edges_of(wire)
    assert len(edges) == 10
    chip, pins, reports, _ = run_chip(wire, reply, seed=int(period * 10))
    assert reports[-1][1] == STATUS_UART and len(reports) == 1
    res = result(chip)
    assert res["status"] == STATUS_UART and res["replies"] == 1 and res["rejects"] == 0
    assert res["mod"] == edges[9] - edges[1]                      # runs 2..9 = 8 bits
    assert chip.lines[0].MOD == res["mod"] and chip.lines[0].T[1] == res["mod"] // 2
    assert_silent(pins, edges[-1])                                 # nothing on O8/O9 while the peer talks
    value, end = decode_uart(pins, period, edges[-1])
    assert value == reply
    assert o8(pins)[-1] == 1 and not any(o9(pins)[end:])           # UART idle (mark) afterwards


@pytest.mark.parametrize("half,inverted,shifts,reply", MAN_CASES)
def test_learns_manchester_and_replies(half, inverted, shifts, reply):
    wire = manchester_wire(half, inverted, shifts=shifts)
    edges = edges_of(wire)
    assert len(edges) == 12
    chip, pins, reports, _ = run_chip(wire, reply, seed=int(half * 10) + inverted)
    status = STATUS_MAN_INV if inverted else STATUS_MAN
    assert [code for _, code in reports] == [status]
    res = result(chip)
    assert res["status"] == status and res["replies"] == 1 and res["rejects"] == 0
    assert res["mod"] == edges[11] - edges[0]                     # 16 half-cells
    assert_silent(pins, edges[-1])
    seen, end = decode_manchester(pins, half, edges[-1])
    assert seen ^ (0xFF if inverted else 0) == reply              # an inverted peer reads the complement
    assert not any(o8(pins)[end:]) and not any(o9(pins)[end:])


# ----------------------------------------------------------------------------- adversarial: silent reject
def glitch_train(idle_level, widths, spacing=60):
    wire = idle(idle_level, LEAD)
    for w in widths:
        wire += idle(1 - idle_level, w) + idle(idle_level, spacing)
    return wire


def manchester_with_runs(half, runs, inverted=0):
    """A Manchester-like burst with explicit run lengths in half-cells (12 edges for 11 runs)."""
    level, wire = 1 ^ inverted, idle(inverted, LEAD)
    for r in runs:
        wire += idle(level, round(r * half))
        level ^= 1
    return wire + idle(inverted, 10)


def _corrupt_preamble():
    # 0x9A = 1001 1010: 12 edges as well, but the runs differ from 0x96.
    return manchester_wire(40, 0, byte=0x9A)


ADVERSARIAL = {
    "glitch_1clk": (glitch_train(1, [1]), E_GLITCH),
    "glitch_3clk": (glitch_train(1, [3]), E_GLITCH),
    "subthreshold_pulse_11clk": (glitch_train(0, [11]), E_GLITCH),
    "lone_pulse_30clk": (glitch_train(0, [30]), E_COUNT),
    "glitch_inside_uart": (uart_wire(40)[:LEAD + 100] + idle(1, 5) + uart_wire(40)[LEAD + 105:], E_GLITCH),
    "clock_burst_2clk": (glitch_train(0, [1] * 20, spacing=1), E_GLITCH),
    "uart_too_fast": (uart_wire(14), E_FAST),
    "manchester_too_fast": (manchester_wire(13, 0), E_FAST),
    "uart_too_slow": (uart_wire(300), E_SLOW),
    "manchester_too_slow": (manchester_wire(130, 1), E_SLOW),
    "manchester_half_above_max": (manchester_wire(125, 0), E_SLOW),
    "truncated_uart": (uart_wire(40)[:LEAD + 40 * 6] + idle(1, 10), E_COUNT),
    "truncated_manchester": (manchester_wire(40, 0)[:LEAD + 40 * 7] + idle(0, 10), E_COUNT),
    "silence_after_one_edge": (idle(1, LEAD) + idle(0, 10), E_COUNT),
    "extra_edges_two_bytes": (uart_wire(40) + uart_wire(40, lead=60), E_COUNT),
    "wrong_uart_byte": (uart_wire(40, byte=0x57), E_COUNT),
    "wrong_ratio_1p5": (manchester_with_runs(40, (1, 1.5, 1, 1, 2, 2, 2, 1, 1, 2, 1)), E_PATTERN),
    "uart_excessive_jitter": (uart_wire(60, shifts={4: 21}), E_PATTERN),
    "manchester_excessive_jitter": (manchester_wire(40, 0, shifts={4: 16}), E_PATTERN),
    "uart_bad_stop_bit": (uart_wire(40, stop=0)[:LEAD + 40 * 11] + idle(1, 10), E_PATTERN),
    "corrupt_preamble_0x9A": (_corrupt_preamble(), E_PATTERN),
    "inverted_uart_idle_low": (cells_to_wire(uart_levels(0x55, idle=0), 40, 0), E_IDLE),
    "manchester_missing_final_edge": (manchester_with_runs(40, (1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1), 0)[:-10]
                                        + idle(1, 10), E_COUNT),
}


@pytest.mark.parametrize("name", sorted(ADVERSARIAL))
def test_rejects_silently_and_rearms(name):
    wire, code = ADVERSARIAL[name]
    chip, pins, reports, rearm = run_chip(wire, 0x2D, seed=sum(map(ord, name)))
    assert reports and reports[0][1] == code, (name, reports)
    assert all(c >= 0xE0 for _, c in reports), "no reply may follow a rejected burst"
    assert_silent(pins)
    res = result(chip)
    assert res["replies"] == 0 and res["rejects"] == len(reports) and res["status"] == reports[-1][1]
    assert len(rearm) == 1 + len(reports), "the learner re-arms after every reject"
    assert chip.lines[0].RUN == 0 and chip.lines[1].ARM == 1


def test_no_activity_stays_armed_and_silent():
    chip, pins, reports, _ = run_chip(idle(1, 20_000), 0x2D, seed=3)
    assert reports == []
    assert_silent(pins)
    assert chip.lines[1].ARM == 1 and chip.lines[1].RUN == 0


# ----------------------------------------------------------------------------- glitch, then recovery on the same image
RECOVERY = {
    "glitch_then_uart": (glitch_train(1, [2]), uart_wire(60, shifts={2: 1}, lead=0), E_GLITCH, "uart", 60, 0x6B),
    "jitter_then_inverted_manchester": (manchester_wire(45, 1, shifts={4: 17}), manchester_wire(45, 1, lead=0),
                                        E_PATTERN, "man_inv", 45, 0x2D),
    "glitch_train_then_manchester": (glitch_train(0, [1, 4, 2, 7]), manchester_wire(33.3, 0, lead=0),
                                     E_GLITCH, "man", 33.3, 0xE7),
    "truncated_then_uart": (uart_wire(50)[:LEAD + 50 * 5] + idle(1, 10), uart_wire(50, lead=0), E_COUNT,
                            "uart", 50, 0x42),
}


@pytest.mark.parametrize("name", sorted(RECOVERY))
def test_recovers_without_reset(name):
    bad, good, code, kind, unit, reply = RECOVERY[name]
    idle_level = bad[-1]
    wire = bad + idle(idle_level, REARM_GAP) + good
    good_start = len(bad) + REARM_GAP
    chip, pins, reports, rearm = run_chip(wire, reply, seed=len(name))
    codes = [c for _, c in reports]
    expected = {"uart": STATUS_UART, "man": STATUS_MAN, "man_inv": STATUS_MAN_INV}[kind]
    assert codes == [code, expected], codes
    assert rearm[1] < good_start, "re-armed before the valid burst"
    assert_silent(pins, good_start + len(good))                    # silent through the bad burst and the training
    res = result(chip)
    assert (res["rejects"], res["replies"]) == (1, 1)
    if kind == "uart":
        assert decode_uart(pins, unit, good_start)[0] == reply
    else:
        seen, _ = decode_manchester(pins, unit, good_start)
        assert seen ^ (0xFF if kind == "man_inv" else 0) == reply


def test_switches_protocol_between_bursts_without_reset():
    """UART, then an inverted Manchester peer (both idle high), then UART again: three replies, one image."""
    first = uart_wire(40)
    second = manchester_wire(50, 1, lead=0)
    third = uart_wire(70, lead=0)
    gap = REARM_GAP + 1500                                          # room for the reply as well
    wire = first + idle(1, gap) + second + idle(1, gap) + third
    chip, pins, reports, _ = run_chip(wire, 0x96, seed=77)
    assert [c for _, c in reports] == [STATUS_UART, STATUS_MAN_INV, STATUS_UART]
    assert decode_uart(pins, 40, len(first) - 1)[0] == 0x96
    seen, _ = decode_manchester(pins, 50, len(first) + gap)
    assert seen ^ 0xFF == 0x96
    assert decode_uart(pins, 70, len(first) + 2 * gap + len(second))[0] == 0x96
    assert result(chip)["replies"] == 3


def test_rearm_latency_is_within_documented_gap():
    """Worst case: 16 records (too many edges) is the longest analysis; it must finish within REARM_GAP."""
    wire = uart_wire(40) + uart_wire(40, lead=60)
    chip, pins, reports, rearm = run_chip(wire, 0x2D, seed=11)
    last_edge = edges_of(wire)[-1]
    assert rearm[1] - last_edge < REARM_GAP
    assert rearm[1] - last_edge > QUIET
