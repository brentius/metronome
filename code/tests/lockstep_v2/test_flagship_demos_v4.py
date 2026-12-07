"""Flagship v4 demos, full chip: the IHP-SRAM RTL against the metronome2 model, cycle by cycle, from the pins.

Four scenarios, each loaded over the SPI host link at SCK = clk/16 after a reset, with identical random
program and data memory contents in the RTL SRAM models and the model (power-up is not zero on silicon):

    flag_learn_uart       fw_auto_learn: idle-high UART 0x55 at 37.5 clocks/bit, learn and reply on O8
    flag_learn_man_inv    fw_auto_learn: inverted Manchester 0x96 at 49.5 clocks/half-cell, learn and reply
    flag_glitch_recover   fw_auto_learn: glitch (silent reject), then valid UART on the same image (no reset)
    flag_tri_hub          examples/tri_protocol_hub.mas: UART in, SPI out with a host-armed MITM bit flip,
                          a Manchester beacon on O11/O12, all overlapping

Every cycle compares uo_out, uio_out and uio_oe (MISO included, so SPI read-backs are compared too). After the
run, independent decoders read the *RTL* pin trace at the peer's nominal rates, ERRSUM is decoded from the RTL's
MISO, and every decoder is shown to reject a mutated trace (negative control).

    python -m pytest code/tests/lockstep_v2/test_flagship_demos_v4.py -v      # model checks + RTL lockstep
    FLAGSHIP_MODEL_ONLY=1 ...                                                  # skip the Icarus runs

The same file is the cocotb test module (FLAGSHIP_SCENARIO set by the runner). Build dir: sim_build_flagship_v4.
"""
from __future__ import annotations

import json
import os
import shutil
import sys
import time
import xml.etree.ElementTree as ET
from pathlib import Path
from random import Random

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
for _p in (HERE, ROOT / "sim" / "reference", ROOT / "code" / "host2", ROOT / "code" / "tests" / "checkers"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from metronome2 import Chip, spi  # noqa: E402
from metronome2_tools.asm import assemble_file, assemble_text  # noqa: E402
from metronome2_tools.check import check  # noqa: E402
from metronome2_tools.image import host_writes  # noqa: E402
from scenarios import HM, IDLE, Scn  # noqa: E402

BUILD = HERE / "sim_build_flagship_v4"
RAW = ROOT / "data" / "raw" / "demos_v4_hardened_20261207"
HALF = 8                  # SCK half period in clocks: SCK = clk/16 for writes and reads
CTRL = HM["CTRL_BASE"]
DATA = HM["DATA_BASE"]


# ============================================================================== shared helpers
class Flagship:
    """A scenario (pin stimulus), its read-backs and its checks over the pin trace."""

    def __init__(self, name, seed):
        self.name, self.seed = name, seed
        self.scn = Scn(name, half=HALF)
        self.reads = {}           # label -> (first step, frames, n)
        self.marks = {}           # label -> step index
        self.checks = []          # fn(trace) -> dict of facts; raise AssertionError on failure
        self.controls = []        # fn(trace) -> None; must raise AssertionError (negative controls)

    def read(self, label, addr, n):
        start = len(self.scn.steps)
        self.scn.read(addr, n)
        self.reads[label] = (start, [st[0] for st in self.scn.steps[start:]], n)

    def load(self, program):
        for address, data, _ in host_writes(program):
            self.scn.write(address, data)

    def drive(self, levels, pin):
        """Drive uio pin `pin` with one level per cycle, starting now."""
        begin = len(self.scn.steps)
        self.marks.setdefault("drive", []).append(begin)
        self.scn.uio = lambda t, _outs, b=begin, lv=levels: lv[min(t - b, len(lv) - 1)] << pin
        self.scn.idle(len(levels))
        self.scn.uio = levels[-1] << pin
        return begin


def decoded_read(trace, flag, label):
    start, frames, n = flag.reads[label]
    return spi.decode_read(frames, trace["outs"][start:start + len(frames)], n)


def uo_bit(trace, bit):
    return [(o[0] >> bit) & 1 for o in trace["outs"]]


def seed_memories(rng_seed, model, dut=None):
    """Identical random contents for program and data memory in the model and (if given) the RTL SRAM models."""
    rng = Random(rng_seed)
    prog = [[rng.getrandbits(64) for _ in range(256)] for _ in range(2)]
    data = rng.randbytes(2048)
    for c in range(2):
        model.cores[c].prog[:] = prog[c]
    model.mem.data[:] = data
    if dut is not None:
        for inst, words in (("u_pmem0", prog[0]), ("u_pmem1", prog[1]),
                            ("u_dmem", [int.from_bytes(data[4 * i:4 * i + 4], "little") for i in range(512)])):
            h = getattr(dut, inst)
            try:
                mem = h.u_sram.i_SRAM_1P_behavioral_bm_bist.memory
            except AttributeError:
                mem = h.mem
            for i, w in enumerate(words):
                mem[i].value = w


def must_fail(fn):
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("negative control: the decoder accepted a mutated trace")


def no_faults(model):
    assert not any(line.TAPMISS for line in model.lines)
    assert not any(thread.LATE or thread.OVR for thread in model.threads)
    assert not any(stream.STARVED for stream in model.mem.streams)
    assert not (model.ctrl.CWOVR or model.ctrl.CONFLICT or model.ctrl.MEMHAZ)
    assert not model.contract_violations


def errsum_zero(trace, flag):
    ctrl = decoded_read(trace, flag, "ctrl")
    assert ctrl[8] == 0, f"ERRSUM {ctrl[8]:#04x}"       # bits: LATE OVR TAPMISS STARVED CONFLICT MEMHAZ CWOVR
    return ctrl


# ============================================================================== protocol decoders (pins only)
def transitions(levels, lo=0, hi=None):
    hi = len(levels) if hi is None else hi
    return [i for i in range(max(lo, 1), hi) if levels[i] != levels[i - 1]]


def decode_uart_reply(o8, o9, period, after):
    rise = o8.index(1, after)
    start = o8.index(0, rise)
    bits = [o8[start + round((k + 0.5) * period)] for k in range(10)]
    assert bits[0] == 0 and bits[9] == 1, f"framing {bits}"
    assert o9[start] == 1 and o9[start - 1] == 0, "O9 frames the reply"
    end = o9.index(0, start)
    assert abs(end - start - 10 * period) <= 10
    return sum(b << i for i, b in enumerate(bits[1:9])), start


def decode_manchester_window(data, enable, cell, after):
    """(bit, complement) half-cells MSB first over one enable-high window; returns (bytes, begin, end)."""
    begin = enable.index(1, after)
    end = enable.index(0, begin)
    cells = round((end - begin) / cell)
    assert abs(end - begin - cells * cell) <= 6 and cells % 8 == 0, (begin, end, cell)
    bits = []
    for k in range(cells):
        first, second = data[begin + round((k + 0.25) * cell)], data[begin + round((k + 0.75) * cell)]
        assert first != second, f"cell {k}: no mid-cell transition"
        bits.append(first)
    return bytes(int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, cells, 8)), begin, end


def cells_wire(levels, unit, idle, shifts=None, lead=200, tail=10):
    shifts = shifts or {}
    cuts = [lead + round(i * unit) + shifts.get(i, 0) for i in range(len(levels) + 1)]
    wire = [idle] * cuts[0]
    for level, (a, b) in zip(levels, zip(cuts, cuts[1:])):
        wire += [level] * (b - a)
    return wire + [idle] * tail


def uart_training(period, shifts=None, lead=200):
    return cells_wire([0, 1, 0, 1, 0, 1, 0, 1, 0, 1], period, 1, shifts, lead)


def manchester_training(half, inverted, shifts=None, lead=200):
    bits = [(0x96 >> (7 - i)) & 1 for i in range(8)]
    return cells_wire([lv ^ inverted for b in bits for lv in (b, 1 - b)], half, inverted, shifts, lead)


# ============================================================================== learner scenarios
def _learner(name, reply, seed, idle_level, bursts, tail):
    from transcribe.fw_auto_learn import RESULT, source
    f = Flagship(name, seed)
    s = f.scn
    s.uio = idle_level << 5
    s.reset()
    program = assemble_text(source(reply))
    assert check(program).errors == []
    f.load(program)
    s.idle(200)
    f.marks["trained"] = []
    for wire in bursts:
        f.drive(wire, 5)
        f.marks["trained"].append(len(s.steps))
    s.idle(tail)
    f.read("result", DATA + RESULT, 8)
    f.read("ctrl", CTRL, 9)
    return f


def learn_uart():
    from transcribe.fw_auto_learn import STATUS_UART
    period, reply = 37.5, 0xA5
    wire = uart_training(period, shifts={2: 1, 5: -1, 8: 2})
    f = _learner("flag_learn_uart", reply, 101, 1, [wire], 4000)
    edges = [i for i in range(1, len(wire)) if wire[i] != wire[i - 1]]

    def reply_ok(trace):
        o8, o9 = uo_bit(trace, 2), uo_bit(trace, 3)
        trained = f.marks["trained"][0]
        assert not transitions(o8, hi=trained) and not transitions(o9, hi=trained), "silent while training"
        value, start = decode_uart_reply(o8, o9, period, trained)
        assert value == reply
        res = decoded_read(trace, f, "result")
        assert res[0] == STATUS_UART and res[1] | res[2] << 8 == edges[9] - edges[1] and res[7] == 1
        ctrl = errsum_zero(trace, f)
        assert ctrl[5] == STATUS_UART                 # HOSTOUT
        return {"reply": hex(value), "reply_start_cycle": start, "learned_mod": res[1] | res[2] << 8,
                "unit": res[3], "hostout": hex(ctrl[5]), "errsum": ctrl[8]}

    def mutated(trace):                                # flip O8 in the middle of data bit 3
        o8, o9 = uo_bit(trace, 2), uo_bit(trace, 3)
        _, start = decode_uart_reply(o8, o9, period, f.marks["trained"][0])
        mid = start + round(4.5 * period)
        o8[mid - 3:mid + 4] = [1 - b for b in o8[mid - 3:mid + 4]]
        assert decode_uart_reply(o8, o9, period, f.marks["trained"][0])[0] == reply

    f.checks.append(reply_ok)
    f.controls.append(mutated)
    return f


def learn_manchester_inverted():
    from transcribe.fw_auto_learn import STATUS_MAN_INV
    half, reply = 49.5, 0x2D
    wire = manchester_training(half, 1, shifts={1: 1, 3: -2, 7: 2, 9: -1})
    f = _learner("flag_learn_man_inv", reply, 202, 1, [wire], 4000)
    edges = [i for i in range(1, len(wire)) if wire[i] != wire[i - 1]]

    def decode(o8, o9):
        seen, begin, end = decode_manchester_window(o8, o9, 2 * half, f.marks["trained"][0])
        assert len(seen) == 1
        return seen[0] ^ 0xFF, begin                  # an inverted peer reads the complement

    def reply_ok(trace):
        o8, o9 = uo_bit(trace, 2), uo_bit(trace, 3)
        trained = f.marks["trained"][0]
        assert not transitions(o8, hi=trained) and not transitions(o9, hi=trained)
        value, begin = decode(o8, o9)
        assert value == reply
        res = decoded_read(trace, f, "result")
        assert res[0] == STATUS_MAN_INV and res[1] | res[2] << 8 == edges[11] - edges[0] and res[7] == 1
        ctrl = errsum_zero(trace, f)
        assert ctrl[5] == STATUS_MAN_INV
        return {"reply": hex(value), "reply_start_cycle": begin, "learned_mod": res[1] | res[2] << 8,
                "unit": res[3], "hostout": hex(ctrl[5]), "errsum": ctrl[8]}

    def mutated(trace):                                # remove the mid-cell transition of cell 2
        o8, o9 = uo_bit(trace, 2), uo_bit(trace, 3)
        _, begin = decode(o8, o9)
        a, b = begin + round(4 * half), begin + round(6 * half)
        o8[a:b] = [o8[a + 5]] * (b - a)
        assert decode(o8, o9)[0] == reply

    f.checks.append(reply_ok)
    f.controls.append(mutated)
    return f


def glitch_recover():
    from transcribe.fw_auto_learn import E_GLITCH, REARM_GAP, STATUS_UART
    period, reply = 50, 0x3C
    glitch = [1] * 200 + [0] * 2 + [1] * (60 + REARM_GAP)
    good = uart_training(period, lead=0)
    f = _learner("flag_glitch_recover", reply, 303, 1, [glitch, good], 4000)

    def reply_ok(trace):
        o8, o9 = uo_bit(trace, 2), uo_bit(trace, 3)
        good_end = f.marks["trained"][1]
        assert not transitions(o8, hi=good_end) and not transitions(o9, hi=good_end), "silent through the reject"
        codes = [c for _, c in trace["hostout"]]
        assert codes == [E_GLITCH, STATUS_UART], codes
        reject_cycle = trace["hostout"][0][0]
        assert f.marks["drive"][0] < reject_cycle < f.marks["drive"][1]
        value, start = decode_uart_reply(o8, o9, period, good_end)
        assert value == reply
        res = decoded_read(trace, f, "result")
        assert (res[0], res[6], res[7]) == (STATUS_UART, 1, 1)
        ctrl = errsum_zero(trace, f)
        return {"hostout_sequence": [hex(c) for c in codes], "reject_cycle": reject_cycle,
                "reply": hex(value), "reply_start_cycle": start, "rejects": res[6], "replies": res[7],
                "errsum": ctrl[8]}

    def mutated(trace):                                # a glitch on O8 during the silent window must be noticed
        o8 = uo_bit(trace, 2)
        o8[f.marks["drive"][1] + 100] ^= 1
        assert not transitions(o8, hi=f.marks["trained"][1])

    def mutated_reply(trace):                          # stop bit of the reply forced low
        o8, o9 = uo_bit(trace, 2), uo_bit(trace, 3)
        _, start = decode_uart_reply(o8, o9, period, f.marks["trained"][1])
        mid = start + round(9.5 * period)
        o8[mid - 3:mid + 4] = [0] * 7
        assert decode_uart_reply(o8, o9, period, f.marks["trained"][1])[0] == reply

    f.checks.append(reply_ok)
    f.controls += [mutated, mutated_reply]
    return f


# ============================================================================== tri-protocol hub scenario
HUB_BIT = 500             # UART and SPI: 500 clocks per bit
HUB_CELL = 300            # beacon: 300 clocks per Manchester cell
BEACON = bytes([0x55, 0x55, 0xD5]) + b"HUB"
MITM_MASK = 0x81


def tri_hub():
    from protocols import spi_decode, uart_encode
    f = Flagship("flag_tri_hub", 404)
    s = f.scn
    s.uio = 1
    s.reset()
    program = assemble_file(ROOT / "code" / "host2" / "examples" / "tri_protocol_hub.mas")
    assert check(program).errors == []
    f.load(program)
    s.idle(100)
    f.marks["loaded"] = len(s.steps)                      # pins are unbound (CS_N reads 0) until the image loads

    good = b"Hi!\x00\xff\x5a\xc3\x0f\x7e\x81"            # ten bytes: the eight-slot ring wraps
    bad_frame = [0] + [(0x55 >> b) & 1 for b in range(8)] + [0]   # low stop bit
    stimulus = uart_encode(good[:4], HUB_BIT, idle_cycles=600)
    bad_at = len(stimulus)
    for bit in bad_frame:
        stimulus += [bit] * HUB_BIT
    stimulus += [1] * 1500
    stimulus += uart_encode(good[4:], HUB_BIT, idle_cycles=0) + [1] * 2000
    frame_windows = []
    for i in range(1, len(stimulus)):
        if stimulus[i - 1] == 1 and stimulus[i] == 0 and (not frame_windows or i > frame_windows[-1][1]):
            frame_windows.append((i, i + 10 * HUB_BIT))

    begin = len(s.steps)
    mitm_after = 6 * 5000 + 2600                         # during byte 6 on the UART, between SPI loads
    split = mitm_after
    s.uio = lambda t, _o, b=begin: stimulus[min(t - b, len(stimulus) - 1)]
    s.idle(split)
    f.marks["mitm_write"] = len(s.steps)
    s.write(CTRL + 4, [MITM_MASK])                        # HOSTIN: arm a one-shot bit flip
    f.marks["mitm_armed"] = len(s.steps)
    s.idle(len(stimulus) - (len(s.steps) - begin))
    s.uio = 1
    s.idle(12_000)                                        # drain the SPI side, more beacon frames
    f.read("queue", DATA, 8)
    f.read("ctrl", CTRL, 9)

    def hub_ok(trace):
        live = f.marks["loaded"]
        sck, mosi = ([0] * live + uo_bit(trace, k)[live:] for k in (2, 3))
        cs_n = [1] * live + uo_bit(trace, 4)[live:]
        bdata, ben = uo_bit(trace, 5), uo_bit(trace, 6)
        txs = spi_decode(sck, mosi, [0] * len(sck), cs_n)
        sent = [tx[0][0] for tx in txs]
        assert all(len(tx[0]) == 1 for tx in txs)
        cs_falls = [t for t in range(1, len(cs_n)) if cs_n[t - 1] and not cs_n[t]]
        # Exactly one byte is altered, by the armed mask: the first loaded after the arm (load = one beat before
        # CS_N falls). The arm time is chosen away from a load beat so the expectation is unambiguous.
        armed = f.marks["mitm_armed"]
        first_after = next(k for k, t in enumerate(cs_falls) if t - HUB_BIT > armed)
        assert all(abs(t - HUB_BIT - armed) > 50 for t in cs_falls)
        expected = list(good)
        expected[first_after] ^= MITM_MASK
        assert sent == expected, ([hex(v) for v in sent], [hex(v) for v in expected])
        codes = [c for _, c in trace["hostout"]]
        assert codes == [0xE2, 0xF0 | first_after], [hex(c) for c in codes]
        # SPI timing: eight rising SCK edges per CS_N-low window, one bit period apart; SCK idle while CS_N high.
        cs_rises = [t for t in range(1, len(cs_n)) if not cs_n[t - 1] and cs_n[t]]
        assert len(cs_falls) == len(cs_rises) == len(good)
        assert all(not c or not k for c, k in zip(sck, cs_n))
        for a, b in zip(cs_falls, cs_rises):
            ups = [t for t in range(a, b) if not sck[t - 1] and sck[t]]
            assert len(ups) == 8 and all(y - x == HUB_BIT for x, y in zip(ups, ups[1:]))
        # Beacon: every complete enable window decodes to the stored frame.
        frames, after = [], 0
        while True:
            try:
                start_hi = ben.index(1, after)
                ben.index(0, start_hi)
            except ValueError:
                break
            payload, b0, b1 = decode_manchester_window(bdata, ben, HUB_CELL, after)
            frames.append((b0, b1, payload))
            after = b1
        assert len(frames) >= 4 and all(p == BEACON for _, _, p in frames), frames
        # Three protocols live at once: a UART frame on P0, an SPI transaction and a beacon frame overlap.
        uart_w = [(begin + a, begin + b) for a, b in frame_windows]
        spi_w = list(zip(cs_falls, cs_rises))
        best = 0
        for ua, ub in uart_w:
            for sa, sb in spi_w:
                for ba, bb, _ in frames:
                    best = max(best, min(ub, sb, bb) - max(ua, sa, ba))
        assert best >= 3000, best
        # Read-backs from the RTL's MISO: the ring holds the last eight accepted bytes (wrapped), ERRSUM = 0.
        queue = decoded_read(trace, f, "queue")
        ring = [None] * 8
        for k, v in enumerate(good):
            ring[k % 8] = v
        assert queue == ring, (queue, ring)
        ctrl = errsum_zero(trace, f)
        assert ctrl[5] == 0xF0 | first_after
        return {"spi_bytes": [hex(v) for v in sent], "mitm_byte_index": first_after,
                "hostout_sequence": [hex(c) for c in codes], "beacon_frames": len(frames),
                "three_way_overlap_cycles": best, "bad_stop_frame_cycle": begin + bad_at,
                "queue": [hex(v) for v in queue], "errsum": ctrl[8]}

    def mutated_spi(trace):                               # one MOSI sample flipped at a rising SCK edge
        mosi, sck = uo_bit(trace, 3), uo_bit(trace, 2)
        t = next(t for t in range(f.marks["mitm_armed"], len(sck)) if not sck[t - 1] and sck[t])
        outs = list(trace["outs"])
        uo, a, b = outs[t]
        outs[t] = (uo ^ (1 << 3), a, b)
        hub_ok({**trace, "outs": outs})

    def mutated_beacon(trace):                            # one beacon half-cell inverted
        ben = uo_bit(trace, 6)
        b0 = ben.index(1, f.marks["mitm_armed"])
        outs = list(trace["outs"])
        for t in range(b0 + 3 * HUB_CELL + 10, b0 + 3 * HUB_CELL + 140):
            uo, a, b = outs[t]
            outs[t] = (uo ^ (1 << 5), a, b)
        hub_ok({**trace, "outs": outs})

    f.checks.append(hub_ok)
    f.controls += [mutated_spi, mutated_beacon]
    return f


SCENARIOS = {"flag_learn_uart": learn_uart, "flag_learn_man_inv": learn_manchester_inverted,
             "flag_glitch_recover": glitch_recover, "flag_tri_hub": tri_hub}


# ============================================================================== model-only run (pure Python)
def run_model(flag):
    model = Chip()
    seed_memories(flag.seed, model)
    outs, hostout = [], []
    prev = (0, 0)
    last = (0, 0, 0)
    for t, (ui, hi, uio, rst_n) in enumerate(flag.scn.steps):
        uio = uio(t, last) if callable(uio) else uio
        hi = hi(t, last) if callable(hi) else hi
        ui = (ui & 0x07) | (hi & 0xF8)
        last = tuple(model.step(ui, uio & 0xFF, rst_n))
        outs.append(last)
        cur = (model.host.OUTV, model.host.OUTB)
        if cur[0] and cur != prev:
            hostout.append((t, cur[1]))
        prev = cur
    return {"outs": outs, "hostout": hostout, "model": model}


def evaluate(flag, trace):
    no_faults(trace["model"])
    facts = {}
    for fn in flag.checks:
        facts.update(fn(trace) or {})
    for fn in flag.controls:
        must_fail(lambda fn=fn: fn(trace))
    facts["negative_controls"] = len(flag.controls)
    return facts


@pytest.mark.parametrize("name", list(SCENARIOS))
def test_flagship_model(name):
    """The scenario's checks on the model alone (fast, no simulator)."""
    flag = SCENARIOS[name]()
    trace = run_model(flag)
    facts = evaluate(flag, trace)
    assert facts["negative_controls"] >= 1


# ============================================================================== RTL lockstep (Icarus + cocotb)
_built = []


def _icarus_build():
    from cocotb_tools.runner import get_runner
    from rtl_sources import SRC, rtl_files
    runner = get_runner("icarus")
    reuse = os.environ.get("FLAGSHIP_REUSE_BUILD") == "1" and (BUILD / "sim.vvp").exists()
    if not _built and not reuse:       # FLAGSHIP_REUSE_BUILD=1: parallel workers share one existing build
        files, defines = rtl_files(ihp_sram=True)
        runner.build(sources=files, hdl_toplevel="tt_um_brentius_metronome", build_dir=BUILD, includes=[SRC],
                     defines=defines, timescale=("1ns", "1ps"), always=True)
        _built.append(True)
    return runner


@pytest.mark.skipif(shutil.which("iverilog") is None or os.environ.get("FLAGSHIP_MODEL_ONLY") == "1",
                    reason="needs iverilog (OSS CAD Suite on PATH)")
@pytest.mark.parametrize("name", list(SCENARIOS))
def test_flagship_rtl_lockstep(name):
    runner = _icarus_build()
    xml = BUILD / f"results_{name}.xml"
    RAW.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    runner.test(hdl_toplevel="tt_um_brentius_metronome", hdl_toplevel_lang="verilog",
                test_module="test_flagship_demos_v4", build_dir=BUILD,
                test_dir=HERE, extra_env={"FLAGSHIP_SCENARIO": name, "FLAGSHIP_RAW": str(RAW)},
                results_xml=str(xml), log_file=RAW / f"{name}_icarus.log")
    root = ET.parse(xml).getroot()
    fails = root.findall(".//failure") + root.findall(".//error")
    assert not fails, f"{name}: {[x.get('message') for x in fails]}"
    summary = json.loads((RAW / f"{name}_summary.json").read_text())
    assert summary["mismatches"] == 0 and summary["passed"]
    summary["pytest_wall_s"] = round(time.time() - t0, 1)
    (RAW / f"{name}_summary.json").write_text(json.dumps(summary, indent=2))


# ============================================================================== cocotb side
if os.environ.get("FLAGSHIP_SCENARIO"):
    import cocotb
    from cocotb.clock import Clock
    from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

    def _val(sig):
        v = sig.value
        return int(v) if v.is_resolvable else None

    @cocotb.test()
    async def flagship_lockstep(dut):
        name = os.environ["FLAGSHIP_SCENARIO"]
        raw = Path(os.environ.get("FLAGSHIP_RAW", RAW))
        flag = SCENARIOS[name]()
        steps = flag.scn.steps
        cocotb.start_soon(Clock(dut.clk, 16, unit="ns").start())
        model = Chip()
        dut.ena.value = 1
        dut.ui_in.value = IDLE
        dut.uio_in.value = 0
        dut.rst_n.value = 1
        seed_memories(flag.seed, model, dut)
        outs, rtl, hostout = (0, 0, 0), [], []
        prev = (0, 0)
        mismatches, first = 0, None
        t0 = time.time()
        for t, (ui, hi, uio, rst_n) in enumerate(steps):
            await FallingEdge(dut.clk)
            uio = uio(t, outs) if callable(uio) else uio
            hi = hi(t, outs) if callable(hi) else hi
            ui = (ui & 0x07) | (hi & 0xF8)
            dut.ui_in.value = ui
            dut.uio_in.value = uio & 0xFF
            dut.rst_n.value = rst_n
            exp = tuple(model.step(ui, uio & 0xFF, rst_n))
            await RisingEdge(dut.clk)
            await ReadOnly()
            got = (_val(dut.uo_out), _val(dut.uio_out), _val(dut.uio_oe))
            rtl.append(got)
            if t % 50_000 == 0:
                dut._log.info(f"{name}: cycle {t}/{len(steps)}, {mismatches} mismatches, {time.time() - t0:.0f} s")
            cur = (model.host.OUTV, model.host.OUTB)
            if cur[0] and cur != prev:
                hostout.append((t, cur[1]))
            prev = cur
            outs = exp
            if got != exp:
                mismatches += 1
                if first is None:
                    first = t
                if mismatches <= 10:
                    dut._log.error(f"cycle {t}: rtl uo/uio/oe={got} model={exp}")
        wall = time.time() - t0
        summary = {"scenario": name, "cycles": len(steps), "mismatches": mismatches, "first_mismatch": first,
                   "seed": flag.seed, "sim_wall_s": round(wall, 1), "spi_sck": "clk/16", "sram": "IHP models",
                   "passed": False}
        try:
            assert mismatches == 0, f"{mismatches} mismatching cycles, first {first}"
            trace = {"outs": rtl, "hostout": hostout, "model": model}
            summary["facts"] = evaluate(flag, trace)
            summary["passed"] = True
        finally:
            raw.mkdir(parents=True, exist_ok=True)
            (raw / f"{name}_summary.json").write_text(json.dumps(summary, indent=2))
            (raw / f"{name}_uo_out.bin").write_bytes(bytes((o[0] or 0) & 0xFF for o in rtl))
        dut._log.info(f"{name}: {len(steps)} cycles, outputs identical, checks passed")
