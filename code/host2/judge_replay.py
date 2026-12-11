#!/usr/bin/env python3
"""One-command replay of Metronome's flexibility demos: one chip design, reprogrammed per protocol.

    python code/host2/judge_replay.py                     # --quick: every demo on the Python cycle model
                                                          # (parallel; under a minute on a 10-core laptop)
    python code/host2/judge_replay.py --list
    python code/host2/judge_replay.py --demo usb_fs_12m --sigrok
    python code/host2/judge_replay.py --demo can_hw_1m --rtl        # full-chip Icarus lockstep
    python code/host2/judge_replay.py --demo jtag_tap --openocd     # unmodified OpenOCD drives the TAP
    add --json for machine-readable output, --out DIR to keep VCDs, logs and report.json

Standard library only for the cycle model (Python 3.12+). Optional tools: sigrok-cli (--sigrok), OpenOCD
(--openocd), Icarus Verilog for --rtl, plus cocotb for --rtl of the two v4 firmware demos.

This file holds no protocol or RTL logic. Stimulus, decoders and checks come from the repository's tests
(code/tests/lockstep_v2, code/tests/openocd). The one addition is a small JTAG host that plays the scan list of
code/tests/openocd/exercise.py without OpenOCD. Exit status: 0 all passed, 1 a check failed, 2 usage or missing tool.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
import types
from collections import deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OSS = Path(os.environ.get("OSS_CAD_SUITE", str(Path.home() / "tools" / "oss-cad-suite")))
EVIDENCE_MODEL = "cycle-model simulated"
EVIDENCE_RTL = "full-chip Icarus RTL + cycle-model lockstep"
BUILTIN = "built-in pin decoder"

# name -> description and the existing scenarios it runs. "weight" is a rough run time, used to start long jobs first.
DEMOS = {
    "usb_fs_12m": dict(
        protocol="USB 1.1 full speed, DATA0 packet", version="v5", bitrate="12 Mbit/s", kind="v5",
        mechanism="direct TX/RX, LCT0/LCT1 NRZI + 6-ones stuffing, MOD2 SE0 EOP",
        core_insns="2 (EOP only), 0 during payload", oracle="sigrok-cli (usb_signalling, usb_packet)",
        sigrok=True, scenarios=["usb_fs", "usb_fs_bad"], weight=5),
    "can_hw_1m": dict(
        protocol="CAN 2.0A data frame (no ACK: loopback)", version="v5", bitrate="1 Mbit/s", kind="v5",
        mechanism="LCT0/LCT1 chained 5-equal-bit stuffing and destuffing", core_insns="0",
        oracle="sigrok-cli (can)", sigrok=True, scenarios=["can", "can_bad"], weight=4),
    "nec_ir_mod2": dict(
        protocol="NEC infrared pulse-distance transmitter", version="v5", kind="v5",
        bitrate="562.5 us unit (run 75x faster)",
        mechanism="two bit periods (MOD/MOD2) chosen per bit by LCT", core_insns="0",
        oracle="sigrok-cli (ir_nec)", sigrok=True, scenarios=["nec_ir"], weight=11),
    "direct_30m": dict(
        protocol="raw serial stream, TX looped back to RX", version="v5", bitrate="30 Mbit/s", kind="v5",
        mechanism="direct SRAM stream to pin and pin to SRAM at MOD=2", core_insns="0",
        oracle=BUILTIN, sigrok=False, scenarios=["direct_mod2"], weight=4),
    "tri_protocol_hub": dict(
        protocol="UART RX + SPI controller + Manchester beacon at once", version="v4", kind="flagship",
        bitrate="120k UART/SPI, 200k Manchester",
        mechanism="one program image (tri_protocol_hub.mas), host-armed bit flip in flight",
        core_insns="firmware-driven", oracle=BUILTIN, sigrok=False, scenarios=["flag_tri_hub"], weight=34),
    "auto_learn": dict(
        protocol="unknown peer: UART or inverted Manchester, with glitch rejection", version="v4",
        bitrate="learned, 0.6-1.6 Mbit/s", kind="flagship",
        mechanism="fw_auto_learn.py measures the peer, then replies in its protocol", core_insns="firmware-driven",
        oracle=BUILTIN, sigrok=False, scenarios=["flag_learn_uart", "flag_learn_man_inv", "flag_glitch_recover"],
        weight=30),
    "jtag_tap": dict(
        protocol="IEEE 1149.1 JTAG TAP (target side)", version="v4", bitrate="TCK 937.5 kHz", kind="jtag",
        mechanism="16-state TAP in firmware (jtag_tap.mas): IDCODE, BYPASS, USERDATA", core_insns="firmware-driven",
        oracle="OpenOCD (--openocd); else exercise.py scan values", sigrok=False, scenarios=["jtag_tap"], weight=25),
}


# ============================================================================== access to the existing builders
def setup_paths():
    """Put the repository's test and model directories on sys.path. The builders live in pytest modules, which only
    use pytest.mark decorators at import time, so a no-op stand-in is enough when pytest is not installed."""
    for rel in ("code/tests/score_lib", "code/tests/sigrok", "code/tests/openocd", "code/tests/checkers",
                "code/tests/lockstep_v2", "code/host2", "sim/reference"):
        path = str(ROOT / rel)
        if path not in sys.path:
            sys.path.insert(0, path)
    try:
        import pytest  # noqa: F401
    except ImportError:
        def decorator_factory(*_args, **_kwargs):
            return lambda fn: fn
        stub = types.ModuleType("pytest")
        stub.mark = types.SimpleNamespace(parametrize=decorator_factory, skipif=decorator_factory)
        sys.modules["pytest"] = stub


def find_sigrok():
    setup_paths()
    import test_v5_features as v5
    return shutil.which("sigrok-cli") or shutil.which(str(v5.SIGROK))


# ============================================================================== JTAG host (cycle model or RTL pins)
# OpenOCD state names, as used by exercise.SCANS, to the names in the independent TAP table (score_lib/indep_more.py).
OPENOCD_STATE = {"RUN/IDLE": "RTI", "IRSHIFT": "ShIR", "IREXIT1": "Ex1IR", "IRPAUSE": "PauIR", "IREXIT2": "Ex2IR",
                 "IRUPDATE": "UpdIR", "DRSHIFT": "ShDR", "DRPAUSE": "PauDR", "DREXIT2": "Ex2DR"}


class JtagHost:
    """Plays irscan / drscan / pathmove on the TCK, TMS and TDI pins through openocd/bridge.RemoteBitbang."""

    def __init__(self, adapter):
        from bridge import TCK, TDI, TMS
        from indep_more import TAP
        self.adapter, self.tap = adapter, TAP
        self.tck, self.tms, self.tdi = TCK, TMS, TDI
        self.state, self.visited = "TLR", set()

    def clock(self, tms, tdi=0):
        pins = tms * self.tms | tdi * self.tdi
        self.adapter.drive(pins)                      # TCK low: the chip updates TDO
        tdo = self.adapter.tdo
        self.adapter.drive(pins | self.tck)           # rising edge: the chip samples TMS and TDI
        self.state = self.tap[self.state][tms]
        self.visited.add(self.state)
        return tdo

    def idle_low(self):
        self.adapter.drive(self.adapter.pins & ~self.tck)

    def reset(self):
        for _ in range(5):
            self.clock(1)
        self.state = "TLR"

    def goto(self, target):
        queue, seen = deque([(self.state, [])]), {self.state}
        while queue:
            state, path = queue.popleft()
            if state == target:
                break
            for tms, nxt in enumerate(self.tap[state]):
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append((nxt, [*path, tms]))
        for tms in path:
            self.clock(tms)

    def shift(self, state, width, value, end="RTI"):
        self.goto(state)
        got = 0
        for i in range(width):
            got |= self.clock(int(i == width - 1), value >> i & 1) << i
        self.goto(end)
        self.idle_low()
        return got

    def run(self, command):
        """One exercise.SCANS command string; returns the value captured by its drscan."""
        result = None
        for part in command.split(";"):
            words, end = part.split(), "RTI"
            if "-endstate" in words:
                at = words.index("-endstate")
                end = OPENOCD_STATE[words[at + 1]]
                del words[at:at + 2]
            if words[0] == "irscan":
                self.shift("ShIR", 4, int(words[2], 0), end)
            elif words[0] == "drscan":
                result = self.shift("ShDR", int(words[2]), int(words[3], 0), end)
            elif words[0] == "pathmove":
                for name in words[1:]:
                    if name == "RESET":
                        self.reset()
                    else:
                        self.goto(OPENOCD_STATE[name])
                self.idle_low()
            else:
                raise ValueError(f"unsupported JTAG command {part!r}")
        return result


def jtag_scans(work, rtl=None):
    """Boot jtag_tap.mas over SPI and run the scan list; with `rtl`, CycleChip compares RTL and model each cycle."""
    from bridge import RemoteBitbang
    from exercise import IDCODE, SCANS, TDO_MASK, CycleChip
    from metronome2 import m

    chip = CycleChip(rtl)
    program_words = chip.boot(work)
    adapter = RemoteBitbang(chip.tick_jtag, int(bool(chip.outputs[0] & TDO_MASK)))
    host = JtagHost(adapter)
    host.reset()
    discovered = host.shift("ShDR", 32, 0)            # the instruction selected by TAP reset is IDCODE
    assert discovered == IDCODE, f"IDCODE after reset {discovered:#010x}, want {IDCODE:#010x}"
    scans = {}
    for label, command, expected in SCANS:
        got = host.run(command)
        assert got == expected, f"scan {label}: {got:#x}, want {expected:#x}"
        scans[label] = hex(got)
    spi_id, errsum = chip.read_status(adapter.pins, work)
    assert spi_id == (0xA0 | m.VERSION) and errsum == 0, f"SPI ID {spi_id:#04x}, ERRSUM {errsum:#04x}"
    assert not chip.model.contract_violations, chip.model.contract_violations
    assert adapter.tdo_edges and all(tck == 0 and delay is not None and 0 <= delay <= 4
                                     for _, tck, delay, _ in adapter.tdo_edges), "TDO must change after TCK falls"
    facts = {"idcode": hex(discovered), "scans": scans, "tap_states_visited": len(host.visited),
             "program_words": program_words, "errsum": errsum, "negative_controls": 0}
    if rtl is not None:
        facts["rtl_compared_cycles"] = chip.compared
    return chip, facts


# ============================================================================== one scenario (runs in a worker)
def _v5(job, work):
    import test_v5_features as v5
    demo, trace, facts, _ = v5._model(job["scenario"])          # model faults, pin checks, negative controls
    model = trace["model"]
    if job["rtl"]:
        trace, compared = _v5_rtl(demo, trace, work)
        facts = {**facts, **v5.evaluate(demo, trace), "rtl_compared_cycles": compared, "mismatches": 0}
    oracle = False
    if job["sigrok"] and demo.decodes:
        v5.SIGROK = Path(job["sigrok"])
        facts.update(v5.run_decodes(demo, trace, work))
        oracle = True
    elif job["keep"] and demo.wires:
        v5.write_vcd(work / f"{demo.name}.vcd", demo, trace)
    return len(trace["outs"]), len(model.trace), facts, oracle


def _v5_rtl(demo, mtrace, work):
    """code/tests/sigrok/vcd_export.py: IHP SRAM models zeroed, every output compared on every cycle."""
    import test_v5_features as v5
    import vcd_export as vx
    if not (vx.OSS / "bin" / "iverilog.exe").exists():          # the helper names Windows binaries; use PATH instead
        run = subprocess.run
        vx.subprocess = types.SimpleNamespace(
            run=lambda cmd, **kw: run([shutil.which(Path(cmd[0]).stem) or cmd[0], *cmd[1:]], **kw))
    n = len(mtrace["outs"])
    uo, uio, oe = (bytes(o[k] for o in mtrace["outs"]) for k in range(3))
    model = vx.Trace(demo.name, "model", mtrace["ui_in"], mtrace["uio_in"], mtrace["rst_n"], uo, uio, oe, 0, n)
    rtl = vx.run_rtl(vx.build_rtl(work / "sim_build"), model, work / "sim_work")
    trace = {**mtrace, "outs": list(zip(rtl.uo, rtl.uio, rtl.oe))}
    v5.save_pins(work / f"{demo.name}_rtl_pins.bin.gz", trace)
    return trace, n


def _flagship(job, work):
    import test_flagship_demos_v4 as v4
    name = job["scenario"]
    flag = v4.SCENARIOS[name]()
    trace = v4.run_model(flag)
    facts = v4.evaluate(flag, trace)
    assert facts["negative_controls"] >= 1
    if job["rtl"]:                                              # the existing cocotb test, outputs redirected
        v4.BUILD, v4.RAW = work.parent / "sim_build", work      # one image per demo, shared by its scenarios
        if not (v4.BUILD / "sim.vvp").exists():
            v4._built.clear()                                   # the helper otherwise builds once per process
        v4.test_flagship_rtl_lockstep(name)
        summary = json.loads((work / f"{name}_summary.json").read_text())
        facts = {**summary["facts"], "rtl_compared_cycles": summary["cycles"], "mismatches": summary["mismatches"]}
    return len(trace["outs"]), len(trace["model"].trace), facts, False


def _jtag(job, work):
    if job["openocd"]:
        return _jtag_openocd(job, work)
    if job["rtl"]:
        with _jtag_rtl_pins(work) as rtl:
            chip, facts = jtag_scans(work, rtl)
        facts["mismatches"] = 0
    else:
        chip, facts = jtag_scans(work)
    return chip.cycles, len(chip.model.trace), facts, False


@contextlib.contextmanager
def _jtag_rtl_pins(work):
    """The live pin pipe of code/tests/openocd/test_openocd_jtag.py."""
    from icarus_pins import IcarusPins
    from rtl_sources import SRC, rtl_files
    sources, defines = rtl_files(ihp_sram=True)
    image = work / "jtag.vvp"
    argv = [shutil.which("iverilog"), "-g2012", "-s", "openocd_pipe", "-I", str(SRC), "-o", str(image),
            *(f"-D{k}={v}" for k, v in defines.items()), *map(str, sources),
            str(ROOT / "code" / "tests" / "openocd" / "pipe_tb.v")]
    done = subprocess.run(argv, capture_output=True, text=True, timeout=300)
    if done.returncode:
        raise RuntimeError(f"iverilog failed:\n{done.stdout}{done.stderr}")
    with IcarusPins([shutil.which("vvp"), str(image)], work) as rtl:
        yield rtl


def _jtag_openocd(job, work):
    """Unmodified OpenOCD over remote_bitbang: exercise.exercise() holds all the assertions."""
    from exercise import exercise
    if job["rtl"]:
        with _jtag_rtl_pins(work) as rtl:
            exercise(job["openocd"], work, rtl)
    else:
        exercise(job["openocd"], work)
    metrics = json.loads((work / "metrics.json").read_text(encoding="utf-8"))
    facts = {"scans": metrics["positive"]["scan_results"], "errsum": metrics["spi_errsum"],
             "program_words": metrics["program_words"], "negative_controls": 1}
    if job["rtl"]:
        facts.update(rtl_compared_cycles=metrics["rtl_compared_cycles"], mismatches=metrics["rtl_pin_mismatches"])
    return metrics["chip_cycles"], None, facts, True


def run_job(job):
    """Run one scenario. Always returns a record; any exception is a FAIL."""
    setup_paths()
    work = Path(job["work"])
    work.mkdir(parents=True, exist_ok=True)
    record = {"scenario": job["scenario"], "status": "FAIL", "cycles": 0, "core_instructions": None,
              "facts": {}, "oracle_ran": False}
    start = time.perf_counter()
    try:
        runner = {"v5": _v5, "flagship": _flagship, "jtag": _jtag}[DEMOS[job["demo"]]["kind"]]
        cycles, insns, facts, oracle = runner(job, work)
        record.update(status="PASS", cycles=cycles, core_instructions=insns, facts=facts, oracle_ran=oracle)
    except (Exception, SystemExit) as error:
        record["error"] = f"{type(error).__name__}: {error}"[:2000]
        record["traceback"] = traceback.format_exc()[-4000:]
    record["wall_s"] = round(time.perf_counter() - start, 1)
    return record


# ============================================================================== orchestration and reports
def run_demos(names, work, *, rtl=False, sigrok=None, openocd=None, keep=False, jobs=None):
    todo = [dict(demo=name, scenario=scenario, rtl=rtl, sigrok=sigrok, openocd=openocd, keep=keep,
                 work=str(work / name / scenario))
            for name in names for scenario in DEMOS[name]["scenarios"]]
    workers = 1 if rtl else min(jobs or os.cpu_count() or 1, len(todo))
    records = [None] * len(todo)

    def done(i, record):
        records[i] = record
        print(f"  {record['status']}  {record['scenario']:<20} {record['wall_s']:>6} s", file=sys.stderr, flush=True)

    if workers <= 1:
        for i, job in enumerate(todo):
            done(i, run_job(job))
    else:
        order = sorted(range(len(todo)), key=lambda i: -DEMOS[todo[i]["demo"]]["weight"])
        with ProcessPoolExecutor(max_workers=workers) as pool:
            pending = {pool.submit(run_job, todo[i]): i for i in order}
            for future in as_completed(pending):
                done(pending[future], future.result())
    results = []
    for name in names:
        info = DEMOS[name]
        mine = [r for job, r in zip(todo, records) if job["demo"] == name]
        passed = all(r["status"] == "PASS" for r in mine)
        oracle = BUILTIN
        if any(r["oracle_ran"] for r in mine):                  # OpenOCD replaces the built-in scan host
            oracle = "OpenOCD" if info["kind"] == "jtag" else f"{BUILTIN} + sigrok-cli"
        elif info["sigrok"] and not sigrok:
            oracle += " (sigrok-cli not requested)"
        results.append({
            "demo": name, "status": "PASS" if passed else "FAIL",
            "evidence_class": EVIDENCE_RTL if rtl else EVIDENCE_MODEL,
            "protocol": info["protocol"], "bitrate": info["bitrate"], "core_instructions": mine[0]["core_instructions"],
            "cycles": sum(r["cycles"] for r in mine),
            "negative_controls": sum(r["facts"].get("negative_controls", 0) for r in mine),
            "oracle": oracle, "sim_s": round(sum(r["wall_s"] for r in mine), 1),
            "error": "; ".join(f"{r['scenario']}: {r['error']}" for r in mine if "error" in r) or None,
            "scenarios": mine,
        })
    return results


def revision():
    try:
        def git(*args):
            return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, timeout=30,
                                  check=True).stdout.strip()
        return {"commit": git("rev-parse", "HEAD"), "dirty": bool(git("status", "--porcelain", "-uno"))}
    except (OSError, subprocess.SubprocessError):
        return None


def table(headers, rows):
    widths = [max(len(str(row[i])) for row in [headers, *rows]) for i in range(len(headers))]
    line = lambda row: "  ".join(str(v).ljust(w) for v, w in zip(row, widths)).rstrip()  # noqa: E731
    return "\n".join([line(headers), line(["-" * w for w in widths]), *map(line, rows)])


def list_text():
    rows = [[n, d["version"], d["protocol"], d["bitrate"], d["core_insns"], d["oracle"]] for n, d in DEMOS.items()]
    mechanisms = "\n".join(f"  {n:<18}{d['mechanism']}" for n, d in DEMOS.items())
    return (table(["DEMO", "VER", "PROTOCOL", "BIT RATE (60 MHz clock)", "CORE INSNS", "ORACLE"], rows)
            + f"\n\nMechanisms:\n{mechanisms}\n\nRun one: python code/host2/judge_replay.py --demo <DEMO>")


def scorecard(report):
    rows = [[r["demo"], r["status"], r["bitrate"],
             "-" if r["core_instructions"] is None else r["core_instructions"], f"{r['cycles']:,}",
             r["negative_controls"], r["oracle"]] for r in report["results"]]
    out = ["Metronome judge replay: one chip design, a different protocol per program",
           f"Evidence class: {report['evidence_class']}"]
    if report["evidence_class"] == EVIDENCE_MODEL:
        out.append("(Python reference model of the chip. This run says nothing about RTL, gates, timing or silicon.)")
    out += ["", table(["DEMO", "RESULT", "BIT RATE", "CORE INSNS", "CYCLES", "NEG", "CHECKED BY"], rows), "",
            "CORE INSNS: instructions executed in the first scenario of the demo. NEG: corrupted traces the check "
            "rejected."]
    for r in report["results"]:
        if r["error"]:
            out.append(f"FAIL {r['demo']}: {r['error']}")
    passed = sum(r["status"] == "PASS" for r in report["results"])
    if passed < len(report["results"]) and not report.get("out"):
        out.append("Rerun with --out DIR to keep the simulator and tool logs.")
    out.append(f"{passed}/{len(report['results'])} demos passed in {report['wall_s']} s")
    if report.get("out"):
        out.append(f"Artifacts: {report['out']}")
    return "\n".join(out)


@contextlib.contextmanager
def stdout_to_stderr():
    """Keep simulator chatter (including child processes) off stdout, so --json output stays parseable."""
    sys.stdout.flush()
    saved = os.dup(1)
    os.dup2(2, 1)
    try:
        with contextlib.redirect_stdout(sys.stderr):
            yield
    finally:
        os.dup2(saved, 1)
        os.close(saved)


def parse_args(argv):
    p = argparse.ArgumentParser(prog="judge_replay.py", description="Replay Metronome's protocol demos.",
                                epilog=f"Demos: {', '.join(DEMOS)}")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="show the demo registry")
    mode.add_argument("--quick", action="store_true", help="run every demo on the cycle model (default)")
    mode.add_argument("--demo", choices=list(DEMOS), metavar="NAME", help="run one demo")
    p.add_argument("--rtl", action="store_true", help="with --demo: full-chip Icarus RTL in lockstep with the model")
    p.add_argument("--sigrok", "--with-sigrok", action="store_true", help="also decode with sigrok-cli")
    p.add_argument("--openocd", action="store_true", help="with --demo jtag_tap: drive the TAP with OpenOCD")
    p.add_argument("--json", action="store_true", help="machine-readable output")
    p.add_argument("--out", type=Path, metavar="DIR", help="keep VCDs, logs and report.json here")
    p.add_argument("--jobs", type=int, metavar="N", help="worker processes for model runs (default: CPU count)")
    args = p.parse_args(argv)
    if args.rtl and not args.demo:
        p.error("--rtl needs --demo NAME (--quick is cycle-model only)")
    if args.openocd and args.demo != "jtag_tap":
        p.error("--openocd needs --demo jtag_tap")
    if args.sigrok and args.demo and not DEMOS[args.demo]["sigrok"]:
        p.error(f"{args.demo} has no sigrok-cli decoder")
    return p, args


def main(argv=None):
    parser, args = parse_args(argv)
    if args.list:
        if args.json:
            demos = [{"name": n, **{k: v for k, v in d.items() if k not in ("kind", "weight", "sigrok")}}
                     for n, d in DEMOS.items()]
            print(json.dumps({"demos": demos}, indent=2))
        else:
            print(list_text())
        return 0

    if sys.version_info < (3, 12):
        parser.error("Python 3.12 or later is needed (the OpenOCD harness uses itertools.batched)")
    setup_paths()
    sigrok = openocd = None
    if args.sigrok:
        sigrok = find_sigrok() or parser.error("--sigrok: sigrok-cli not found (put it on PATH or set SIGROK_CLI)")
    if (args.rtl or args.openocd) and (OSS / "bin").is_dir():
        os.environ["PATH"] = os.pathsep.join([str(OSS / "bin"), str(OSS / "lib"), os.environ.get("PATH", "")])
    if args.openocd:
        openocd = shutil.which("openocd") or parser.error("--openocd: openocd not found on PATH")
    if args.rtl:
        if not (shutil.which("iverilog") and shutil.which("vvp")):
            parser.error("--rtl: iverilog and vvp not found (put them on PATH or set OSS_CAD_SUITE)")

    names = [args.demo] if args.demo else list(DEMOS)
    start = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="judge_replay_", ignore_cleanup_errors=True) as tmp:
        work = args.out.resolve() if args.out else Path(tmp)
        with stdout_to_stderr() if args.rtl else contextlib.nullcontext():
            results = run_demos(names, work, rtl=args.rtl, sigrok=sigrok, openocd=openocd, keep=bool(args.out),
                                jobs=args.jobs)
        report = {"mode": "demo" if args.demo else "quick", "passed": all(r["status"] == "PASS" for r in results),
                  "evidence_class": EVIDENCE_RTL if args.rtl else EVIDENCE_MODEL,
                  "clock_hz_assumed": 60_000_000, "wall_s": round(time.perf_counter() - start, 1),
                  "python": platform.python_version(), "platform": platform.platform(), "revision": revision(),
                  "out": str(work) if args.out else None, "results": results}
        if args.out:
            work.mkdir(parents=True, exist_ok=True)
            (work / "report.json").write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
    print(json.dumps(report, indent=2, default=str) if args.json else scorecard(report))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
