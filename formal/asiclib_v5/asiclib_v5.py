"""Run the local ASIClib CLI on Metronome v5 with one elaboration fix.

Usage (from the repository root, OSS CAD Suite on PATH):

    python formal/asiclib_v5/asiclib_v5.py gen formal/asiclib_v5/metronome_v5.toml \
        -o formal/asiclib_v5/lean/MetronomeV5/Model.lean --workdir <dir>

Why a wrapper: v5 `src/project.v` instantiates the 11 replicated freeze flops
(`md2_freeze_ff`) with an *instance* (cell) attribute `keep_hierarchy = "yes"` so that
synthesis keeps them as separate flops. ASIClib's elaboration script
(`asiclib.yosys.script`, ASIClib 2cc9169) clears only the *module* attribute
(`setattr -mod -unset keep_hierarchy *`), so Yosys's `flatten` leaves those 11 cells
unflattened and `asiclib gen` stops with
"instance g_frz_line[0].u_frz of md2_freeze_ff was not flattened".

The fix appends `setattr -unset keep_hierarchy */a:keep_hierarchy` (clear the cell
attribute too) right after ASIClib's own module-attribute line. It is a Yosys
attribute only: `md2_freeze_ff` is a plain synchronous-reset D flop, so the flattened
netlist has the same cycle semantics. The RTL under `src/` is read byte-for-byte
unchanged (ASIClib's source digest is over the original files) and the ASIClib
checkout is not modified; the patch lives only in this process.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path

ASICLIB = Path(os.environ.get("ASICLIB_ROOT", Path(__file__).resolve().parents[3] / "ASIClib"))
sys.path.insert(0, str(ASICLIB / "frontend"))

from asiclib import yosys  # noqa: E402

MODULE_LINE = "setattr -mod -unset keep_hierarchy *"
CELL_LINE = "setattr -unset keep_hierarchy */a:keep_hierarchy"

_script = yosys.script


def script(design, out_json, read_dff=True):
    text = _script(design, out_json, read_dff)
    if design.cuts:
        raise SystemExit("asiclib_v5.py: the cell-attribute fix assumes no [cuts]")
    if MODULE_LINE not in text:
        raise SystemExit("asiclib_v5.py: ASIClib's elaboration script changed; re-check the fix")
    return text.replace(MODULE_LINE, MODULE_LINE + "\n" + CELL_LINE, 1)


yosys.script = script

if __name__ == "__main__":
    from asiclib.cli import main

    sys.exit(main())
