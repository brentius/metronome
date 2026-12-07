"""Full-chip RTL check of the UART-TX digest fixture (SPEC v2 section 12.2 `MCTL`/`MISR`).

The bench applies `digest_fixture.waveform` to the chip. It decodes the four
MISR bytes from MISO and compares them with the fold of the simulated output
register wires and the Lean golden value. It also checks the 8N1 frame on O8.

The falling-edge sample after applying `wave[t]` records the state at
cycle t + 1. The analysis prepends a sample to align indices to the cycle
numbers used by the waveform and proof.

A per-cycle CSV is written only when `DUMP_CSV` names a path (pytest passes `DIGEST_DUMP`), so reruns never overwrite
earlier raw evidence.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import digest_fixture as fx  # noqa: E402

GOLDEN = {0x00: 0x15309501, 0x55: 0x3B0BB9E6, 0xFF: 0xE7972DB1}


def _val(sig) -> int:
    """The signal as an int, or -1 while it is still X (before the reset synchroniser has settled)."""
    v = sig.value
    try:
        return int(v)
    except ValueError:
        return -1


@cocotb.test()
async def digest_readback(dut):
    payload = int(os.environ.get("DIGEST_PAYLOAD", "0x55"), 0)
    wave = fx.waveform(payload)
    sch = fx.schedule(wave)

    cocotb.start_soon(Clock(dut.clk, 16, unit="ns").start())
    dut.ena.value = 1
    dut.uio_in.value = 0
    dut.rst_n.value = wave[0][1]
    await FallingEdge(dut.clk)                 # mid-cycle 0: apply the first input
    dut.ui_in.value = wave[0][0]

    samples, misrs, mens = [], [], []
    for t in range(len(wave)):
        await FallingEdge(dut.clk)             # mid-cycle t+1: registers hold the cycle-(t+1) state
        samples.append((_val(dut.uo_out), _val(dut.uio_out), _val(dut.uio_oe)))
        misrs.append(_val(dut.misr))
        mens.append(_val(dut.men))
        if t + 1 < len(wave):
            dut.ui_in.value = wave[t + 1][0]
            dut.rst_n.value = wave[t + 1][1]

    dump = os.environ.get("DUMP_CSV")
    if dump:
        Path(dump).parent.mkdir(parents=True, exist_ok=True)
        with open(dump, "x", encoding="utf-8", newline="\n") as fh:   # exclusive: never overwrite raw evidence
            fh.write("t,uo,uio_out,uio_oe,misr,men\n")
            for t in range(len(samples)):
                fh.write(f"{t},{samples[t][0]},{samples[t][1]},{samples[t][2]},{misrs[t]},{mens[t]}\n")

    # RTL sample t is the simulated state of the cycle after wave[t], i.e. the model's `outs[t + 1]`.
    outs = [samples[0]] + samples
    lo, hi = sch["lo"], sch["hi"]
    got = fx.readback(outs, wave)
    want = fx.expected(outs, lo, hi)
    value = sum(b << (8 * i) for i, b in enumerate(got))
    frame = fx.frame_ok(outs, sch["settle"], payload)

    dut._log.info(f"RTL readback {[hex(b) for b in got]} = {value:#010x}; pin fold over [{lo}, {hi}) = {want:#010x}; "
                  f"UART frame on O8: {frame}")
    assert len(got) == 4, got
    assert value == want, (
        f"SPI MISR readback {value:#010x} != pin-register fold {want:#010x} "
        f"(window [{lo}, {hi}), enable W={sch['enable_write']}, disable W={sch['disable_write']})")
    assert value == GOLDEN[payload], f"SPI readback {value:#010x} differs from the Lean golden value"
    assert frame, f"O8 (uo_out[2]) does not carry 8N1 {payload:#04x} from cycle {sch['settle']}"
    assert misrs[lo - 1] == 0
    assert mens[lo - 1:hi - 1] == [1] * (hi - lo)
    assert mens[hi - 1] == 0 and misrs[hi - 1] == want
