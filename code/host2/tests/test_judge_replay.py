"""Tests for code/host2/judge_replay.py. Cycle-model only: nothing here starts Icarus.

    python -m pytest code/host2/tests/test_judge_replay.py -v      # about a minute (one full --quick run)
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
CLI = ROOT / "code" / "host2" / "judge_replay.py"
DEMOS = ["usb_fs_12m", "can_hw_1m", "nec_ir_mod2", "direct_30m", "tri_protocol_hub", "auto_learn", "jtag_tap"]
MODEL = "cycle-model simulated"


def cli(*args):
    return subprocess.run([sys.executable, str(CLI), *args], cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace", timeout=900)


def cli_json(*args):
    done = cli(*args, "--json")
    assert done.returncode == 0, done.stdout[-4000:] + done.stderr[-4000:]
    return json.loads(done.stdout)


def test_list_json():
    report = cli_json("--list")
    assert [d["name"] for d in report["demos"]] == DEMOS
    for demo in report["demos"]:
        for key in ("protocol", "version", "mechanism", "bitrate", "core_insns", "oracle"):
            assert demo[key], (demo["name"], key)


def test_list_table():
    done = cli("--list")
    assert done.returncode == 0, done.stderr
    assert all(name in done.stdout for name in DEMOS)


def test_quick_json_runs_every_demo_on_the_model_only():
    report = cli_json("--quick")
    assert report["mode"] == "quick" and report["passed"] is True
    assert report["evidence_class"] == MODEL
    results = {r["demo"]: r for r in report["results"]}
    assert list(results) == DEMOS
    for r in results.values():
        assert r["status"] == "PASS" and r["evidence_class"] == MODEL and r["cycles"] > 0, r
    assert results["usb_fs_12m"]["core_instructions"] == 2          # EOP only; none during the payload
    for name in ("can_hw_1m", "nec_ir_mod2", "direct_30m"):
        assert results[name]["core_instructions"] == 0, name
    learner = [s["scenario"] for s in results["auto_learn"]["scenarios"]]
    assert learner == ["flag_learn_uart", "flag_learn_man_inv", "flag_glitch_recover"]
    tap = results["jtag_tap"]["scenarios"][0]["facts"]
    assert tap["idcode"] == "0x4d455401" and tap["tap_states_visited"] == 16 and tap["errsum"] == 0


def test_single_demo_json_and_kept_artifacts(tmp_path):
    report = cli_json("--demo", "direct_30m", "--out", str(tmp_path))
    assert report["mode"] == "demo" and report["passed"] is True and report["evidence_class"] == MODEL
    (result,) = report["results"]
    facts = result["scenarios"][0]["facts"]
    assert facts["mbit_s"] == 30.0 and facts["bytes"] == 32 and facts["negative_controls"] >= 1
    assert result["oracle"] == "built-in pin decoder"
    assert json.loads((tmp_path / "report.json").read_text())["passed"] is True


def test_scorecard_labels_the_evidence_class():
    done = cli("--demo", "direct_30m")
    assert done.returncode == 0, done.stdout + done.stderr
    assert f"Evidence class: {MODEL}" in done.stdout
    assert "PASS" in done.stdout and "Icarus RTL +" not in done.stdout


@pytest.mark.parametrize("args", [["--demo", "nope"], ["--rtl"], ["--quick", "--rtl"],
                                  ["--demo", "can_hw_1m", "--openocd"], ["--list", "--quick"]])
def test_usage_errors_exit_2(args):
    assert cli(*args).returncode == 2


def test_requested_but_missing_oracle_is_an_error_not_a_silent_skip(monkeypatch):
    import judge_replay
    monkeypatch.setattr(judge_replay, "find_sigrok", lambda: None)
    with pytest.raises(SystemExit) as stop:
        judge_replay.main(["--demo", "can_hw_1m", "--sigrok"])
    assert stop.value.code == 2


def test_a_failing_check_is_reported_as_fail(monkeypatch, capsys):
    import judge_replay
    judge_replay.setup_paths()
    import test_v5_features

    def broken(name, demo=None):
        raise AssertionError("injected: wire bits differ")

    monkeypatch.setattr(test_v5_features, "_model", broken)
    code = judge_replay.main(["--demo", "direct_30m", "--json", "--jobs", "1"])
    report = json.loads(capsys.readouterr().out)
    assert code == 1 and report["passed"] is False
    assert report["results"][0]["status"] == "FAIL"
    assert "injected" in report["results"][0]["error"]


@pytest.mark.parametrize("demo", ["direct_30m", "jtag_tap"])
def test_runs_without_pytest_and_never_writes_into_data_raw(demo):
    """The scenario builders live in pytest modules that default to data/raw; the CLI needs neither. An audit hook
    fails any file open for writing under data/ in the CLI process (--jobs 1: everything runs in that process)."""
    code = f"""
import os, runpy, sys
data = os.path.normcase({str(ROOT / "data")!r})
def hook(event, args):
    if event == "open" and isinstance(args[0], str) and set(str(args[1] or "")) & set("wax+"):
        if os.path.normcase(os.path.abspath(args[0])).startswith(data):
            raise RuntimeError("write into data/: " + args[0])
sys.addaudithook(hook)
sys.modules["pytest"] = None
sys.argv = [{str(CLI)!r}, "--demo", {demo!r}, "--json", "--jobs", "1"]
runpy.run_path({str(CLI)!r}, run_name="__main__")
"""
    done = subprocess.run([sys.executable, "-c", code], cwd=ROOT, capture_output=True, text=True, timeout=600)
    assert done.returncode == 0, done.stdout[-3000:] + done.stderr[-3000:]
    assert json.loads(done.stdout)["passed"] is True


def test_every_flagship_rtl_scenario_has_a_built_image(monkeypatch, tmp_path):
    """The flagship helper builds once per process; each scenario run must still find its image. Fake simulator."""
    import types

    import judge_replay
    judge_replay.setup_paths()
    import test_flagship_demos_v4 as v4

    class FakeRunner:
        def build(self, build_dir, **_kwargs):
            Path(build_dir).mkdir(parents=True, exist_ok=True)
            (Path(build_dir) / "sim.vvp").write_text("fake image")

    def fake_lockstep(name):
        v4._icarus_build()                                   # the real build-once logic
        assert (v4.BUILD / "sim.vvp").exists(), f"{name}: no image in {v4.BUILD}"
        v4.RAW.mkdir(parents=True, exist_ok=True)
        (v4.RAW / f"{name}_summary.json").write_text(json.dumps({"facts": {}, "cycles": 1, "mismatches": 0}))

    runner = types.ModuleType("cocotb_tools.runner")
    runner.get_runner = lambda _sim: FakeRunner()
    monkeypatch.setitem(sys.modules, "cocotb_tools", types.ModuleType("cocotb_tools"))
    monkeypatch.setitem(sys.modules, "cocotb_tools.runner", runner)
    monkeypatch.setattr(v4, "_built", [])
    monkeypatch.setattr(v4, "BUILD", v4.BUILD)
    monkeypatch.setattr(v4, "RAW", v4.RAW)
    monkeypatch.setattr(v4, "SCENARIOS", {"a": lambda: None, "b": lambda: None})
    monkeypatch.setattr(v4, "run_model", lambda _flag: {"outs": [0], "model": types.SimpleNamespace(trace=[])})
    monkeypatch.setattr(v4, "evaluate", lambda _flag, _trace: {"negative_controls": 1})
    monkeypatch.setattr(v4, "test_flagship_rtl_lockstep", fake_lockstep)
    for name in ("a", "b"):
        judge_replay._flagship({"scenario": name, "rtl": True}, tmp_path / "demo" / name)
