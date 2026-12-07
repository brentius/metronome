"""Static and live OpenOCD checks for the Metronome TAP."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / 'code/host2'), str(ROOT / 'sim/reference'),
                str(HERE.parent / 'lockstep_v2')]

from metronome2_tools.asm import assemble_text
from metronome2_tools.check import check

PROGRAM = ROOT / 'code/host2/examples/jtag_tap.mas'


def test_assembly():
    program = assemble_text(PROGRAM.read_text(encoding='utf-8'))
    report = check(program)
    assert not report.errors, report.errors
    assert all(0 <= address < 256 for core in range(2) for address in program.words(core))
    assert all(line.tap(tap) == 65535 for line in program.lines.values() for tap in range(3))


def evidence_dir(tmp_path, backend):
    root = Path(os.environ.get('OPENOCD_EVIDENCE_DIR', tmp_path)).resolve()
    path = root / backend
    path.mkdir(parents=True)
    return path


def openocd_binary():
    binary = shutil.which('openocd')
    if binary is None:
        pytest.fail('openocd is required on PATH')
    return binary


def test_live_cycle_model(tmp_path):
    from exercise import exercise

    exercise(openocd_binary(), evidence_dir(tmp_path, 'model'))


def test_live_full_chip_icarus(tmp_path):
    from exercise import exercise
    from icarus_pins import IcarusPins
    from rtl_sources import SRC, rtl_files

    openocd = openocd_binary()
    evidence = evidence_dir(tmp_path, 'rtl')
    build = tmp_path / 'sim_build'
    build.mkdir()
    sources, defines = rtl_files(ihp_sram=True)
    image = build / 'openocd.vvp'
    argv = ['iverilog', '-g2012', '-s', 'openocd_pipe', '-I', str(SRC), '-o', str(image),
            *(f'-D{name}={value}' for name, value in defines.items()),
            *map(str, sources), str(HERE / 'pipe_tb.v')]
    (evidence / 'iverilog.argv.json').write_text(json.dumps(argv, indent=2) + '\n', encoding='utf-8')
    with (evidence / 'iverilog.log').open('wb') as log:
        subprocess.run(argv, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=30)
    with IcarusPins(['vvp', str(image)], evidence) as rtl:
        exercise(openocd, evidence, rtl)
