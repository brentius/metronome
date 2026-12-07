"""Cross-check the Lean SPI load waveform (`Metronome.E2E.Load`) against the toolchain's cycle-accurate loader.

`sim/reference/metronome2/spi.py::write_frames` is the loader waveform the RTL testbench and the cycle model share
(`spi_write`/`spi_read` in the tests), and `metronome2_tools.image.spi_streams` is the toolchain's framing of an
image's ordered writes. This script regenerates the expected waveform from the image with those two functions and
compares it cycle by cycle with the waveform `spiLoad`/`hostWrite` produce in Lean (`DumpWave.lean`, run under
`lake env lean --run`).

It also checks that the generated `Images/UartTx.lean` data equals `host_writes(prog)` and that consecutive host
writes in the generated waveform are at least 128 cycles apart (D24, SPEC v2 §9: no two configuration writes in
consecutive cycles; at clk/16 a byte takes 128 cycles).

Usage (from the repository root): python lean/e2e/check_load.py
Exit code 0 on success; prints the first mismatch otherwise.
"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
ROOT = LEAN.parent
for p in (ROOT / "sim" / "reference", ROOT / "code" / "host2"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from metronome2 import spi                                   # noqa: E402
from metronome2_tools.asm import assemble_file               # noqa: E402
from metronome2_tools.image import host_writes, spi_streams   # noqa: E402

SRC = ROOT / "code" / "host2" / "examples" / "uart_tx.mas"
GEN = LEAN / "Metronome" / "E2E" / "Images" / "UartTx.lean"
DUMP = HERE / "DumpWave.lean"
HOSTIN = 0x2404
BYTE = 0xA5
HALF = 8


def lake_exe() -> str:
    exe = shutil.which("lake")
    if exe:
        return exe
    home = Path(os.environ.get("USERPROFILE", str(Path.home()))) / ".elan" / "bin" / "lake.exe"
    if home.exists():
        return str(home)
    raise FileNotFoundError("lake not found (install elan or put lake on PATH)")


def lean_wave() -> list[tuple[int, int, int]]:
    out = subprocess.run([lake_exe(), "env", "lean", "--run", str(DUMP)],
                         cwd=str(LEAN), capture_output=True, text=True, check=True).stdout
    lines = [ln for ln in out.splitlines() if ln.strip()]
    assert lines and lines[0].startswith("#len "), lines[:3]
    n = int(lines[0].split()[1])
    wave = [tuple(int(x) for x in ln.split()) for ln in lines[1:]]
    assert len(wave) == n, (len(wave), n)
    assert all(len(w) == 3 for w in wave), "expected `ui uio rst_n` lines"
    return wave


def lean_writes() -> list[tuple[int, bytes]]:
    """Parse the `writes` data out of the generated Lean file."""
    text = GEN.read_text(encoding="utf-8")
    start = text.index("def writes : List (Nat × List Nat) := [")
    body = text[start:].split("[", 1)[1]
    writes = []
    for line in body.splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith("]"):
            break
        addr, rest = line.split(", [", 1)
        addr = int(addr.strip().lstrip("("), 16)
        vals = rest.split("]", 1)[0]
        writes.append((addr, bytes(int(v.strip(), 16) for v in vals.split(","))))
    return writes


def main() -> int:
    prog = assemble_file(SRC)
    writes = host_writes(prog)
    ok = True

    lw = lean_writes()
    py = [(a, bytes(d)) for a, d, _ in writes]
    if lw != py:
        ok = False
        print(f"FAIL: Lean image data differs from host_writes: {len(lw)} vs {len(py)} items")
        for i, (x, y) in enumerate(zip(lw, py)):
            if x != y:
                print(f"  first difference at write {i}: {x} vs {y}")
                break
    else:
        print(f"OK: Images/UartTx.lean holds all {len(lw)} ordered host writes of the image")
        print(f"    image bytes: {sum(len(d) for _, d in lw)} in {len(lw)} writes")

    # expected waveform: 4 cycles with rst_n low, 4 idle, one SPI frame per coalesced write, then one more frame
    # writing BYTE to CTRL.HOSTIN.  `spi_streams` returns the frame *bytes* (0x02, addr hi, addr lo, data...).
    exp = [(2, 0, 0)] * 4 + [(spi.IDLE, 0, 1)] * 4
    starts = []
    for fr in spi_streams(writes):
        assert fr[0] == 0x02, fr[:4]
        addr, data = (fr[1] << 8) | fr[2], fr[3:]
        starts.append(len(exp))
        exp += [(u, 0, 1) for u in spi.write_frames(addr, data, HALF)]
    n_writes = len(starts)
    exp += [(u, 0, 1) for u in spi.write_frames(HOSTIN, bytes([BYTE]), HALF)]

    got = lean_wave()
    if got != exp:
        ok = False
        print(f"FAIL: Lean waveform differs from the toolchain loader: {len(got)} vs {len(exp)} cycles")
        for i, (g, e) in enumerate(zip(got, exp)):
            if g != e:
                print(f"  first difference at cycle {i}: Lean {g} vs toolchain {e}")
                break
    else:
        print(f"OK: Lean waveform matches spi.write_frames cycle by cycle ({len(got)} cycles)")

    # D24: every byte takes 8 SCK periods of 16 cycles = 128 cycles, so consecutive host writes are >= 128 cycles
    # apart (they are exactly 128 apart inside a frame and far apart across frames).  Check the SCK spacing is
    # uniform and count the bytes written.
    sck = [i for i in range(1, len(exp)) if (exp[i][0] & spi.SCK) and not (exp[i - 1][0] & spi.SCK)]
    gaps = [b - a for a, b in zip(sck, sck[1:])]
    n_bytes = len(spi_streams(writes)) * 3 + sum(len(d) for _, d, _ in writes) + 4
    if not gaps or min(gaps) < 16 or max(gaps) > 128 + 8:
        ok = False
        print(f"FAIL: unexpected SCK spacing: {sorted(set(gaps))}")
    else:
        print(f"OK: {len(sck)} SCK rising edges, spacing in {sorted(set(gaps))} cycles; "
              f"{n_bytes} bytes written => host writes >= 128 cycles apart (D24)")

    print(f"{'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
