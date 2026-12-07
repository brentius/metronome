"""Validate .score files rendered by the OCaml Score_dsl with the Python reference (code/score).

For every file given (or every *.score in a given directory):
  1. parse it with score.parse and require no E- diagnostics from score.check;
  2. if code/score/lib/<protocol>.score exists, encode the same transaction with both scores
     (Codec.encode_all) and require identical resolved buses, then decode that bus with both
     scores for every role and require identical events with ok=True.

Usage (repository root):  python code/hardcaml/scores/check_scores.py code/hardcaml/scores [more...]
Exit status 0 only when every file passes.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "code" / "score"))

from score import Codec, check, parse  # noqa: E402

LIB = ROOT / "code" / "score" / "lib"

# one representative transaction per protocol (event formats: code/score/NOTES.md "Codec interface")
EVENTS = {
    "uart_8n1": [("data", b) for b in (0x00, 0x55, 0xA5, 0xFF, 0x3C)],
    "spi_mode0": [("select",), ("out", 0xA5), ("in", 0x5A), ("out", 0x01), ("in", 0xFE), ("deselect",),
                  ("select",), ("out", 0x7E), ("in", 0x81), ("deselect",)],
    "hdlc": [("addr", 0x03), ("ctrl", 0x10), ("info", bytes([0x7E, 0xFF, 0x1F, 0x55]))],
}


def files_from(args):
    for a in args:
        p = Path(a)
        if p.is_dir():
            yield from sorted(p.glob("*.score"))
        else:
            yield p


def check_one(path: Path) -> list[str]:
    problems = []
    sc = parse(path.read_text(encoding="utf-8"))
    errs = [d for d in check(sc) if d.code.startswith("E-")]
    problems += [f"{d}" for d in errs]
    print(f"{path.name}: protocol {sc.name}, roles {sc.roles}, {len(sc.prods)} productions, "
          f"{len(errs)} errors")
    lib = LIB / f"{sc.name}.score"
    if errs or not lib.exists() or sc.name not in EVENTS:
        if not lib.exists():
            print(f"  (no library counterpart {lib.name}; parse/check only)")
        return problems
    ref = parse(lib.read_text(encoding="utf-8"))
    ev = EVENTS[sc.name]
    enc_a, enc_b = Codec(sc).encode_all(ev), Codec(ref).encode_all(ev)
    wa, wb = enc_a.bus.wires, enc_b.bus.wires
    if wa != wb or enc_a.bus.n != enc_b.bus.n:
        diff = [w for w in set(wa) | set(wb) if wa.get(w) != wb.get(w)]
        problems.append(f"encoded bus differs from {lib.name} on wires {sorted(diff)}")
    else:
        print(f"  bus identical to {lib.name}: {len(wa)} wires x {enc_a.bus.n} chip cycles")
    for role in sc.roles:
        ra, rb = Codec(sc).decode(role, enc_a.bus), Codec(ref).decode(role, enc_a.bus)
        if not ra.ok:
            problems.append(f"{role}: decode not ok: {ra.notes}")
        if ra.events != rb.events:
            problems.append(f"{role}: decoded events differ: {ra.events} vs {rb.events}")
        else:
            print(f"  {role}: decode ok={ra.ok}, {len(ra.events)} events, same as {lib.name}")
    return problems


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    failed = 0
    for p in files_from(argv):
        try:
            probs = check_one(p)
        except Exception as e:                      # parse errors are ScoreError with line:col
            probs = [f"{type(e).__name__}: {e}"]
        for pr in probs:
            print(f"  FAIL {p.name}: {pr}")
        failed += bool(probs)
    print("PASS" if not failed else f"FAIL ({failed} file(s))")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
