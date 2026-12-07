"""Mirror of the Lean UART output predicate on the reference cycle model, for all 256 bytes.

`Metronome.E2E.UartTx.okL` is a decidable predicate on the `Machine.pinsOut` trace. Reproducing it here on the Python
reference model (`sim/reference/metronome2`) is a cheap sanity check of the predicate's shape before paying for a
`native_decide`; it is model evidence, not proof (the Lean check is the authoritative one, and `ChipCut` connects the
machine spec to the RTL).

Stimulus (same as the Lean instance): reset pulse, the image loaded over SPI at clk/16, one host write of the byte to
CTRL.HOSTIN, then idle. The predicate: O8 (`uo_out[2]`, `(uo >> 2) & 1`) is high up to the first falling edge (the
start bit) within `maxWait` cycles of the end of the host-write transaction; then 8N1, LSB first: start bit 0, the
eight data bits, a full-length high stop bit, then high (idle). The ten bit lengths (start + 8 data + stop) must be a
length-10 window of the line generator's beat-length pattern (mirrors `okL'` after the 2026-11-27 stop-bit fix).

Beat-length pattern: line 0 is `inc = 6, mod = 3125, pre = 0` (115200 Hz at 60 MHz, exact). From phase `p` a beat
lasts `ceil((3125 - p) / 6)` cycles and the phase after a beat is `p + 6*len - 3125`; from phase 0 the phases are
0,1,2,3,4,5,0,... so the beat lengths repeat with period 6: 521,521,521,521,521,520 (sum 3125 cycles = 6 beats).
The six rotations are the six possible alignments of a frame to the free-running beat.

Usage (from the repository root): python lean/e2e/check_spec_model.py [nbytes]
"""
from __future__ import annotations

import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
ROOT = LEAN.parent
for p in (ROOT / "sim" / "reference", ROOT / "code" / "host2"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from metronome2 import Chip, spi                              # noqa: E402
from metronome2_tools.asm import assemble_file                # noqa: E402
from metronome2_tools.image import host_writes, spi_streams   # noqa: E402

SRC = ROOT / "code" / "host2" / "examples" / "uart_tx.mas"
HOSTIN = 0x2404
PATTERN = [521, 521, 521, 521, 521, 520]
MAXWAIT = 2600          # cycles after the host-write transaction for the start bit
TAIL = MAXWAIT + sum(PATTERN) + 1024     # idle cycles after the frame (the Lean horizon is chosen similarly)
O8 = 8                  # index of O8 in the machine's `out` (uo_out bit 2 = out[8])


def o8(sample) -> int:
    return (sample[0] >> 2) & 1


def ok_l(b: int, samples: list, S: int, N: int) -> tuple[bool, int, int]:
    """(passed, start cycle offset t0 - S, matched beat-pattern rotation)."""
    if N > len(samples):
        return (False, -1, -1)
    j = None
    for i in range(min(MAXWAIT, N - S)):
        if o8(samples[S + i]) == 0:
            j = i
            break
    if j is None:
        return (False, -1, -1)
    t0 = S + j
    for k in range(6):
        ds = [PATTERN[(k + i) % 6] for i in range(10)]
        if t0 + sum(ds) > N:
            continue
        segs = [(0, ds[0])] + [((b >> i) & 1, ds[i + 1]) for i in range(8)] + [(1, ds[9])]
        idx, good = t0, True
        for lvl, ln in segs:
            if any(o8(x) != lvl for x in samples[idx:idx + ln]):
                good = False
                break
            idx += ln
        if good and all(o8(x) == 1 for x in samples[idx:N]):
            return (True, j, k)
    return (False, j, -1)


def stimulus(ncycles_tail: int):
    prog = assemble_file(SRC)
    frames = []
    for fr in spi_streams(host_writes(prog)):
        assert fr[0] == 0x02, fr
        frames += list(spi.write_frames((fr[1] << 8) | fr[2], fr[3:], 8))
    return prog, frames, ncycles_tail


def main(argv: list[str]) -> int:
    nbytes = int(argv[0]) if argv else 256
    prog, frames, tail = stimulus(TAIL)
    chip = Chip()
    # reset pulse, 4 cycles rst_n low and 4 idle, as the Lean stimulus
    for _ in range(4):
        chip.step(spi.IDLE, 0, 0)
    for _ in range(4):
        chip.step(spi.IDLE, 0, 1)
    chip.run(frames)
    n_load = chip.cycle
    print(f"load: {n_load} cycles, {len(spi_streams(host_writes(prog)))} transactions")

    t0s, ks, fails, t_start = [], set(), [], time.time()
    for b in range(nbytes):
        n0 = chip.cycle
        chip.run(spi.write_frames(HOSTIN, bytes([b]), 8))
        S = chip.cycle            # first cycle after the host-write transaction (index into `samples`)
        samples = [None] * S      # we only hand the predicate the samples from S on
        out = chip.run([spi.IDLE] * tail)
        samples += out
        N = len(samples)
        ok, off, k = ok_l(b, samples, S, N)
        if not ok:
            fails.append(b)
            print(f"byte 0x{b:02X}: FAIL (start offset {off}, rotation {k})")
        else:
            t0s.append(off)
            ks.add(k)
    dt = time.time() - t_start
    print(f"bytes checked: {nbytes}, failures: {len(fails)}")
    print(f"start-bit offset after the write: min {min(t0s) if t0s else -1}, max {max(t0s) if t0s else -1}")
    print(f"matched beat rotations: {sorted(ks)}")
    print(f"model time: {dt:.1f} s")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
