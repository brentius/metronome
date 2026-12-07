"""pytest entry for the UART-TX digest fixture on the full RTL (digest_tb.py).

    source code/tools/env.sh && python -m pytest code/tests/digest -q

The bench simulates the full chip with IHP behavioral SRAM models. Set
`DIGEST_DUMP=<path>.csv` to save one CSV per payload. The dump opens files
exclusively so each run preserves earlier evidence.
"""
from __future__ import annotations

import os
import shutil
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lockstep_v2"))
from rtl_sources import SRC, rtl_files  # noqa: E402


@pytest.mark.skipif(shutil.which("iverilog") is None, reason="needs iverilog (source code/tools/env.sh)")
@pytest.mark.parametrize("payload", ["0x00", "0x55", "0xFF"])
def test_digest_readback(payload):
    from cocotb_tools.runner import get_runner
    files, defines = rtl_files()
    build = HERE / "sim_build" / "digest"
    env = {"DIGEST_PAYLOAD": payload}
    dump = os.environ.get("DIGEST_DUMP")
    if dump:
        path = Path(dump).resolve()          # the bench runs in `test_dir`, so resolve before handing it over
        env["DUMP_CSV"] = str(path.with_name(path.stem + f"_{payload}" + path.suffix))
    r = get_runner("icarus")
    r.build(sources=files, hdl_toplevel="tt_um_brentius_metronome", build_dir=build, includes=[SRC],
            defines=defines, timescale=("1ns", "1ps"), always=True)
    xml = build / "results.xml"
    r.test(hdl_toplevel="tt_um_brentius_metronome", test_module="digest_tb", build_dir=build, test_dir=HERE,
           results_xml=str(xml), extra_env=env)
    root = ET.parse(xml).getroot()
    fails = root.findall(".//failure") + root.findall(".//error")
    assert not fails, [f.get("message") for f in fails]
    ran = [tc for tc in root.iter("testcase") if tc.find("skipped") is None]
    assert len(ran) == 1, f"expected one test to run, ran {len(ran)}"
