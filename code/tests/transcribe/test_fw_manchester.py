"""Control the training waveform outside the chip and decode the reply from its pins."""

import subprocess
import sys
from itertools import pairwise
from pathlib import Path
from random import Random

import pytest

from harness import load
from metronome2 import Chip
from metronome2_tools.asm import assemble_text
from metronome2_tools.check import check
from metronome2_tools.image import host_writes, image_writes, read_image


def training_wire(half, inverted, shifts=None):
    levels = [level for bit in (1, 0, 0, 1, 0, 1, 1, 0) for level in (bit, 1 - bit)]
    shifts = shifts or {}
    cuts = [96 + round(i * half) + shifts.get(i, 0) for i in range(17)]
    return ([inverted] * cuts[0] +
            [level ^ inverted for level, (a, b) in zip(levels, pairwise(cuts)) for _ in range(b - a)] +
            [inverted] * 8)


def decode_reply(pins, half, inverted):
    active = [i for i, byte in enumerate(pins) if byte & 8]
    assert active and active == list(range(active[0], active[-1] + 1))
    assert len(active) == pytest.approx(16 * half, abs=4)
    assert all(not byte & 4 for i, byte in enumerate(pins) if i < active[0] or i > active[-1])
    result = 0
    for i in range(8):
        def level(n):
            return (pins[active[0] + round(n * half)] >> 2) & 1

        first, second = level(2 * i + 0.5), level(2 * i + 1.5)
        assert first != second
        result = (result << 1) | (first ^ inverted)
    return result


def run_chip(program, stimulus, *, limit=6000):
    chip = Chip()
    rng = Random(19)
    chip.mem.data[:] = rng.randbytes(len(chip.mem.data))
    for core in chip.cores:
        core.prog[:] = [rng.getrandbits(64) for _ in core.prog]
    for _ in range(4):
        chip.step(2, stimulus[0] << 5)
    load(chip, program)
    pins = []
    for t in range(limit):
        level = stimulus[t] if t < len(stimulus) else stimulus[-1]
        pins.append(chip.step(2, level << 5)[0])
        if chip.host.OUTV:
            pins.extend(chip.step(2, level << 5)[0] for _ in range(4))
            break
    else:
        pytest.fail("firmware did not report completion")
    assert not any(line.TAPMISS for line in chip.lines)
    assert not any(thread.LATE or thread.OVR for thread in chip.threads)
    assert not any(stream.STARVED for stream in chip.mem.streams)
    assert not (chip.ctrl.CWOVR or chip.ctrl.CONFLICT or chip.ctrl.MEMHAZ or chip.contract_violations)
    return chip, pins


@pytest.mark.parametrize("half,inverted,shifts,reply", [
    (32.5, 0, {0: 2, 1: -2, 3: 2, 4: -2, 13: 2, 16: -2}, 0x2D),
    (49.5, 1, {1: 1, 3: -2, 7: 2, 9: -1}, 0x2D),
    (116, 1, {0: -2, 1: 2, 13: -2, 15: 2}, 0xFF),
])
def test_learns_rate_and_polarity_and_sends_fresh_byte(half, inverted, shifts, reply):
    from transcribe.fw_manchester import RESULT, source

    program = assemble_text(source(reply))
    assert check(program).errors == []
    chip, pins = run_chip(program, training_wire(half, inverted, shifts))
    assert chip.host.OUTB == 1
    measured = int.from_bytes(chip.mem.data[RESULT:RESULT + 2], "little")
    assert measured == round(16 * half) + shifts.get(16, 0) - shifts.get(0, 0)
    assert chip.lines[0].T == [0xFFFF, measured // 2, 0xFFFF]
    assert chip.mem.data[RESULT + 2] == inverted
    assert decode_reply(pins, measured / 16, inverted) == reply


@pytest.mark.parametrize("half,shifts", [(16, {}), (61, {5: 15}), (116, {1: 5})])
def test_refuses_bad_training(half, shifts):
    from transcribe.fw_manchester import source

    chip, pins = run_chip(assemble_text(source(0x2D)), training_wire(half, 0, shifts))
    assert chip.host.OUTB == 2
    assert not any(byte & 0x0C for byte in pins)


def test_times_out_without_training():
    from transcribe.fw_manchester import source

    chip, pins = run_chip(assemble_text(source(0x2D)), [0], limit=160_000)
    assert chip.host.OUTB == 3
    assert not any(byte & 0x0C for byte in pins)


def test_cli_exports_board_image(tmp_path):
    from transcribe.fw_manchester import source

    host = Path(__file__).resolve().parents[2] / "host2"
    destination = tmp_path / "manchester.json"
    result = subprocess.run(
        [sys.executable, "-m", "transcribe", "manchester-image", str(destination), "--reply", "0x2D"],
        cwd=host, capture_output=True, text=True,
    )
    assert result.returncode == 0, result.stderr
    assert image_writes(read_image(destination)) == [
        (address, data) for address, data, _ in host_writes(assemble_text(source(0x2D)))
    ]
