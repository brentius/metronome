"""Cross-check the Lean TMMASK stimulus against the Python harness and reference model.

The Lean scenario (`lean/MetronomeV5/Tmmask.lean`) rebuilds the pin waveform of
`code/tests/lockstep_v2/test_v5_features.py::tmmask` from SPI primitives. This
script runs the Python harness (`Demo` + `run_model`, the metronome2 reference
model), and requires that the per-cycle `ui_in`, `uio_in` and `rst_n` written by
`lake build MetronomeV5.Check` (`lean_stimulus_tmmask{0,1}.hex`) are identical,
then prints what the reference model reads back over SPI. Exit 0 on a match.

    python formal/asiclib_v5/crosscheck_stimulus.py
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / "data" / "raw" / "asiclib_v5_20261208"
for p in (ROOT / "code" / "tests" / "lockstep_v2", ROOT / "sim" / "reference", ROOT / "code" / "host2",
          ROOT / "code" / "tests" / "sigrok"):
    sys.path.insert(0, str(p))

import test_v5_features as T  # noqa: E402


def main() -> int:
    ok = True
    report = {}
    for mask in (0, 1):
        demo = T.tmmask(mask)
        trace = T.run_model(demo)
        py = [bytes(trace[k]) for k in ("ui_in", "uio_in", "rst_n")]
        lines = (RAW / f"lean_stimulus_tmmask{mask}.hex").read_text().split()
        lean = [bytes.fromhex(x) for x in lines]
        same = lean == py
        ok &= same
        reads = {k: T.decoded(trace, demo, k) for k in demo.reads}
        report[f"tmmask_{mask}"] = {
            "cycles_python": len(py[0]), "cycles_lean": len(lean[0]) if lean else 0,
            "stimulus_identical": same,
            "sha256_ui_uio_rst": hashlib.sha256(b"".join(py)).hexdigest(),
            "read_starts": {k: v[0] for k, v in demo.reads.items()},
            "reference_model_reads": reads,
            "reference_model_uio_oe_values": sorted({o[2] for o in trace["outs"]}),
            "reference_model_faults": T.faults(trace["model"]),
        }
    text = json.dumps(report, indent=2)
    (RAW / "crosscheck_stimulus.json").write_text(text + "\n", encoding="utf-8")
    print(text)
    print("MATCH" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
