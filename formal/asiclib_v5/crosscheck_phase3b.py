"""Rebuild the Phase 3B pin scenarios and compare every cycle with Lean.

Run after exporting the Lean traces with check_phase3b.lean.
Each CSV row is a pre-edge output sample and the input applied on that edge.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / "data/raw/asiclib_v5_phase3b_20261208"
sys.path[:0] = [str(ROOT / "sim/reference"), str(ROOT / "code/host2")]

from metronome2 import Chip, m, spi  # noqa: E402
from metronome2_tools import v5_tables as vt  # noqa: E402

PINS = ("ui_in", "uio_in", "ena", "rst_n", "uo_out", "uio_out", "uio_oe")
DATA = m.HOST_MAP["DATA_BASE"]
BASE_TX, BASE_RX = 0x100, 0x400
A0 = vt.lut5(lambda i: i & 1)
TX_OUT_BIT = 2  # OUT8 -> uo_out[2]; the peer wires that pin to P1.


def addr(block, index=0, offset=0):
    return m.HOST_MAP[f"{block}_BASE"] + index * m.HOST_STRIDE[block] + offset


@dataclass
class Wave:
    loopback: bool = False
    frames: list[tuple[int, int, int]] = field(default_factory=list)
    reads: dict[str, tuple[int, list[int], int]] = field(default_factory=dict)
    start: int = 0

    def extend(self, frames, rst_n=1):
        self.frames.extend((ui, int(self.start > 0), rst_n) for ui in frames)

    def reset(self):
        self.extend([spi.IDLE] * 3, rst_n=0)
        self.extend([spi.IDLE] * 6)

    def write(self, address, data):
        self.extend(spi.write_frames(address, data, half_period=4))

    def read(self, label, address):
        frames = spi.read_frames(address, 1)
        self.reads[label] = (len(self.frames), frames, 1)
        self.extend(frames)

    def setup_tx(self, payload):
        self.reset()
        self.write(DATA + BASE_TX, payload)
        self.stream(0, False, BASE_TX, len(payload))
        self.write(addr("OUT", 8), [4, 0x24, 0, 0, *A0.to_bytes(4, "little")])

    def stream(self, k, rx, base, length):
        self.write(addr("STREAM", k), [int(rx), *base.to_bytes(2, "little"), *length.to_bytes(2, "little"), 0, 0])
        self.write(addr("SRT", k, 2), [1])

    def start_lines(self, nlines, cycles):
        for k in range(nlines):
            self.write(vt.lrt_addr(k, vt.LRT_CTL), [2])
        self.extend([spi.IDLE] * 40)
        self.start = len(self.frames)
        self.extend([spi.IDLE] * cycles)


def mod2(selected):
    w = Wave()
    w.setup_tx(bytes([0x55]))
    sel = vt.MOD2_BIT0 if selected else vt.MOD2_OFF
    w.write(vt.line_addr(0), vt.line_cfg(mod=8, mod2=13, v5=vt.v5_byte(mod2_sel=sel, ser=vt.SER_TX)))
    w.start_lines(1, 100)
    return w


def lct(stuffed):
    w = Wave(loopback=True)
    w.setup_tx(bytes([0xFE, 0x00]))
    w.stream(1, True, BASE_RX, 1)
    w.write(vt.lct_addr(0), vt.usb_tx_lct() if stuffed else vt.usb_tx_nostuff_lct())
    w.write(vt.lct_addr(1), vt.usb_rx_lct())
    w.write(vt.line_addr(0), vt.line_cfg(mod=16, v5=vt.v5_byte(ser=vt.SER_TX, lct_en=1)))
    w.write(vt.line_addr(1), vt.line_cfg(mod=16, t0=8, edge=vt.edge_byte(1, 1), pins=1, snap=0, lut0=A0,
                                        v5=vt.v5_byte(ser=vt.SER_RX, str_sel=1, lct_en=1, lct_mode=vt.LCT_RX_DIFF)))
    w.start_lines(2, 300)
    stat = vt.lrt_addr(1, vt.LRT_STAT)
    w.read("rx", DATA + BASE_RX)
    w.read("stat_before", stat)
    w.write(stat, [vt.STAT_TAPMISS])
    w.read("stat_after_tapmiss_w1c", stat)
    w.write(stat, [vt.STAT_LCTERR])
    w.read("stat_after_lcterr_w1c", stat)
    return w


def reference(w):
    chip = Chip()
    rows, post_edge = [], []
    for ui, start, rst_n in w.frames:
        uo, uio, oe = chip.outputs()
        ext = start | (((uo >> TX_OUT_BIT) & 1) << 1 if w.loopback else 0)
        pad = (uio & oe) | (ext & ~oe)
        rows.append((ui, pad, 1, rst_n, uo, uio, oe))
        post_edge.append(chip.step(ui, pad, rst_n))
    reads = {label: spi.decode_read(frames, post_edge[start:start + len(frames)], n)
             for label, (start, frames, n) in w.reads.items()}
    return rows, reads, len(chip.trace)


def pin_edges(rows, start, end):
    levels = [(row[4] >> TX_OUT_BIT) & 1 for row in rows[start:end]]
    return [i for i, (prev, curr) in enumerate(zip(levels, levels[1:]), 1) if prev != curr]


def compare(name, w, raw):
    py, reads, core_moves = reference(w)
    with (raw / f"lean_{name}.csv").open(newline="", encoding="utf-8") as file:
        reader = csv.reader(file)
        header = tuple(next(reader))
        if header != PINS:
            raise ValueError(f"{name}: expected {PINS}, found {header}")
        lean = [tuple(map(int, row)) for row in reader]

    with (raw / f"python_{name}.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file)
        writer.writerow(PINS)
        writer.writerows(py)

    differences = [dict(cycle=i, lean=a, python=b) for i, (a, b) in enumerate(zip(lean, py)) if a != b]
    matches = lean == py
    return matches and core_moves == 0, {
        "cycles_lean": len(lean), "cycles_python": len(py), "start_cycle": w.start,
        "all_pin_rows_identical": matches, "matched_rows": min(len(lean), len(py)) - len(differences),
        "first_mismatch": differences[0] if differences else None,
        "python_sha256_row_major_bytes": hashlib.sha256(bytes(v for row in py for v in row)).hexdigest(),
        "tx_edge_offsets": pin_edges(py, w.start, w.start + (300 if w.loopback else 100)),
        "read_start_cycles": {label: start for label, (start, _, _) in w.reads.items()},
        "python_miso_reads": reads, "python_executed_core_instructions": core_moves,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw-dir", type=Path, default=RAW)
    args = parser.parse_args()
    results = {}
    passed = True
    cases = {"mod2_off": mod2(False), "mod2_on": mod2(True), "lct_stuffed": lct(True), "lct_illegal": lct(False)}
    for name, wave in cases.items():
        matched, results[name] = compare(name, wave, args.raw_dir)
        passed &= matched

    report = json.dumps(results, indent=2) + "\n"
    (args.raw_dir / "crosscheck_phase3b.json").write_text(report, encoding="utf-8")
    print(report, end="")
    print("MATCH" if passed else "MISMATCH")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
