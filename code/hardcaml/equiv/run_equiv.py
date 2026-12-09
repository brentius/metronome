"""Run the md2_line equivalence harness (Yosys equiv_* and optionally EQY) with negative controls.

    python run_equiv.py --gate PATH      prove src/md2_line.v == PATH (module md2_line_hc)
    python run_equiv.py --self           smoke check: gate = src/md2_line.v renamed to md2_line_hc
    python run_equiv.py --proxy          gate = proxy/md2_line_hc_proxy.v (hand transcription of
                                         lib/md2_line.ml, Hardcaml naming style; not Hardcaml output)

Options: --eqy (also run eqy -f md2_line.eqy), --eqy-negative (require a counterexample for the
first mutant), --log-dir DIR (copy logs), --yosys/--eqy-bin PATH, --jobs N (parallel partitions).

All formal checks use HAS_LCT=1. Where `make` is missing (native Windows), EQY generates the
partitions in setup mode and the runner invokes SBY directly on each generated proof configuration.

EQY verdicts (v0.70): the job verdict is a file named after it (md2_line/PASS, md2_line/FAIL,
md2_line/UNKNOWN after --setup), not md2_line/status; each partition's verdict is the first word of
strategies/<partition>/sby/status. A native run counts as PASS (or FAIL) only when exit code (0 or 2),
verdict file, logged DONE line and partition statuses all agree; anything else is an error.

Steps, in a temporary workspace for each invocation:
  1. build/md2_line_hc.v <- the gate;
  2. yosys -s check_equiv.ys          must PASS (exit 0, "Equivalence successfully proven");
  3. for each mutant in MUTANTS: build/md2_line_mutant.v <- src/md2_line.v with one injected bug,
     yosys -s check_mutant.ys          must FAIL (non-zero exit, unproven $equiv cells);
  4. with --eqy: eqy -f md2_line.eqy  must PASS.
Exit status 0 only when every expectation holds.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GOLD = ROOT / "src" / "md2_line.v"

# (name, exact text in src/md2_line.v, replacement): each is a real behavioural change
MUTANTS = [
    ("ignore_tmmask", "tapmiss_ev = miss_ev & ~c_tmmask;", "tapmiss_ev = miss_ev;"),
    ("lcterr_clear_wins", "err <= (rx_act & lct_rx & step_e[7]) | (err & ~(h_stat_we & h_d[1]));",
     "err <= ((rx_act & lct_rx & step_e[7]) | err) & ~(h_stat_we & h_d[1]);"),
    ("tapmiss_clear_bit", "tapmiss <= tapmiss_ev | (tapmiss & ~(h_stat_we & h_d[0]));",
     "tapmiss <= tapmiss_ev | (tapmiss & ~(h_stat_we & h_d[1]));"),
    ("inwin_wrap_and", "((ph >= c_wlo) || (ph <= c_whi))", "((ph >= c_wlo) && (ph <= c_whi))"),
    ("move_over_host_run", "wire        run_f = h_ctl_we ? h_d[0] : run_c;",
     "wire        run_f = ctl_we ? ctl_d[0] : (h_ctl_we ? h_d[0] : run_c);"),
    ("no_d28_start_commit", "if (starting)  committed <= comm_start;",
     "if (starting)  committed <= committed;"),
    ("held_ignores_frz", "if (!frz) held <= hold;", "held <= hold;"),
    ("follower_sync_kept_on_wrap", "sp <= beat ? 1'b1 : (wrap ? 1'b0 : sp);", "sp <= beat ? 1'b1 : sp;"),
]


def rename_module(text: str, new: str) -> str:
    out, n = re.subn(r"\bmodule\s+md2_line\b", f"module {new}", text, count=1)
    assert n == 1, "module md2_line not found"
    return out


def make_gate(text: str) -> str:
    """Give the self and EQY mutant gates the LCT configuration of the emitted twin."""
    gate = rename_module(text, "md2_line_hc")
    gate, n = re.subn(r"(\bparameter\s+integer\s+HAS_LCT\s*=\s*)0\b", r"\g<1>1", gate)
    assert n == 1, "expected exactly one HAS_LCT parameter with default 0"
    return gate


def run(cmd, log: Path, workspace: Path) -> tuple[int, str]:
    p = subprocess.run(cmd, cwd=workspace, capture_output=True, text=True)
    out = p.stdout + p.stderr
    log.write_text(out, encoding="utf-8")
    return p.returncode, out


def summary(out: str) -> str:
    keep = [l.strip() for l in out.splitlines()
            if "Found " in l and "$equiv" in l or "Equivalence successfully proven" in l
            or "Unproven $equiv" in l or "ERROR" in l or "DONE (" in l or "Proved" in l
            or "proved designs equivalent" in l or "partitions not proven" in l]
    return " | ".join(dict.fromkeys(keep))[:400]


def eqy_partitions(work: Path) -> list[str]:
    """Partition names listed in work/partition.list; empty if absent or malformed."""
    plist = work / "partition.list"
    if not plist.is_file():
        return []
    parts = []
    for raw in plist.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        fields = line.split()
        if len(fields) < 2:
            return []
        parts.append(fields[1])
    return parts


def eqy_targets(work: Path) -> list[Path]:
    """Strategy status paths listed in work/summary_targets.list, verified 1-to-1 against partition.list."""
    tfile = work / "summary_targets.list"
    parts = eqy_partitions(work)
    if not tfile.is_file() or not parts or len(parts) != len(set(parts)):
        return []
    remaining = set(parts)
    targets = []
    root = work.resolve()
    for line in tfile.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        relative = Path(line.strip())
        if relative.anchor or len(relative.parts) != 4:
            return []
        part = relative.parts[1]
        if relative.parts != ("strategies", part, "sby", "status") or part not in remaining:
            return []
        target = work / relative
        if target.resolve() != root / relative:
            return []
        remaining.remove(part)
        targets.append(target)
    return [] if remaining else targets


def read_status(path: Path) -> str:
    """First word of a per-partition status file (SBY's <partition>/status, or the strategy's status
    written by EQY's run.sh: "PASS", "FAIL", "PASS (cached)", ...); ERROR when absent or empty."""
    fields = path.read_text(encoding="utf-8").split() if path.exists() else []
    return fields[0] if fields else "ERROR"


EQY_JOB_VERDICTS = ("PASS", "FAIL", "UNKNOWN", "ERROR", "TIMEOUT")
DONE_LINE = re.compile(
    r"^(EQY|SBY)\s+\d+:\d+:\d+\s+\[([^\]]+)\]\s+"
    r"DONE \((PASS|FAIL|UNKNOWN|ERROR|TIMEOUT), rc=(\d+)\)\s*$"
)


def eqy_job_status(work: Path) -> str:
    """Job-level EQY verdict. EQY (v0.70, EqyJob.final) writes a file NAMED after the verdict
    (work/PASS, work/FAIL, work/UNKNOWN in --setup mode, ...) and never work/status; setup_workdir
    deletes all of them before a run. Exactly one must exist, otherwise ERROR."""
    found = [v for v in EQY_JOB_VERDICTS if (work / v).is_file()]
    return found[0] if len(found) == 1 else "ERROR"


def logged_done(out: str, tool: str, expected_job: str | None = None) -> tuple[str, int] | None:
    """Read the last complete DONE line from the tool and verify its job name."""
    for line in reversed(out.splitlines()):
        match = DONE_LINE.fullmatch(line)
        if match and match[1] == tool:
            if expected_job is None or match[2] == expected_job:
                return match[3], int(match[4])
            return None
    return None


def classify_partitions(statuses: list[str]) -> str:
    """PASS when every partition proved; FAIL when at least one counterexample and nothing other
    than PASS/FAIL (an UNKNOWN, ERROR or missing status is never read as a counterexample)."""
    if statuses and all(s == "PASS" for s in statuses):
        return "PASS"
    if "FAIL" in statuses and set(statuses) <= {"PASS", "FAIL"}:
        return "FAIL"
    return "ERROR"


def native_verdict(work: Path, rc: int, out: str) -> tuple[str, str]:
    """Verdict of a full `eqy` run (make available). PASS or FAIL only when the exit code, the
    verdict file, the logged DONE line, summary lines and every partition status (checked against
    partition.list) agree; anything else is ERROR. EQY exits 0 on PASS and 2 on FAIL."""
    job = eqy_job_status(work)
    targets = eqy_targets(work)
    statuses = [read_status(t) for t in targets]
    parts = classify_partitions(statuses)
    done = logged_done(out, "EQY", expected_job=work.name)
    has_proved = "Successfully proved designs equivalent" in out
    has_failed = "Failed to prove equivalence" in out or "Could not prove equivalence" in out
    detail = (f"EQY exit {rc}, job {job}, log DONE {done[0] + ', rc=' + str(done[1]) if done else None}, "
              f"{statuses.count('PASS')}/{len(statuses)} partitions proved")
    if job == parts == "PASS" and rc == 0 and done == ("PASS", 0) and has_proved and not has_failed:
        return "PASS", detail
    if job == parts == "FAIL" and rc == 2 and done == ("FAIL", 2) and has_failed and not has_proved:
        return "FAIL", f"{detail}, {statuses.count('FAIL')} counterexample(s)"
    return "ERROR", f"{detail}, partition results {sorted(set(statuses))}; {summary(out)}"


def eqy_without_make(targets: list[Path], jobs: int, log: Path) -> list[str]:
    """Run the single SBY strategy specified by md2_line.eqy for each EQY partition, reconcile the SBY
    status file against the SBY process return code and DONE log line, and write the strategy status
    file so the work directory reads the same as after a native run."""
    from concurrent.futures import ThreadPoolExecutor

    def one(target: Path) -> tuple[str, str]:
        strategy = target.parent
        partition = strategy.parent.name
        config = f"{partition}.sby"
        process = subprocess.run(["sby", "-f", config], cwd=strategy, capture_output=True, text=True)
        sby_out = process.stdout + process.stderr
        file_status = read_status(strategy / partition / "status")
        done = logged_done(sby_out, "SBY", expected_job=partition)
        if process.returncode == 0 and file_status in ("PASS", "FAIL") and done == (file_status, 0):
            status = file_status
        else:
            status = "ERROR"
        target.write_text(status + "\n", encoding="utf-8")
        return status, f"{status:8s} {partition}\n{sby_out}"

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        results = list(ex.map(one, targets))
    log.write_text("\n".join(details for _, details in results), encoding="utf-8")
    return [status for status, _ in results]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--gate", type=Path)
    g.add_argument("--self", action="store_true")
    g.add_argument("--proxy", action="store_true")
    ap.add_argument("--eqy", action="store_true")
    ap.add_argument("--eqy-negative", action="store_true",
                    help="also run EQY with the first mutant as the gate; require a counterexample")
    ap.add_argument("--log-dir", type=Path)
    ap.add_argument("--yosys", default="yosys")
    ap.add_argument("--eqy-bin", default="eqy")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    a = ap.parse_args()

    # Preserve explicit tool paths relative to the checked-in harness directory.
    for option in ("yosys", "eqy_bin"):
        executable = getattr(a, option)
        if Path(executable).name != executable:
            setattr(a, option, str(HERE / executable))

    with tempfile.TemporaryDirectory(prefix="md2_equiv_") as tmp:
        staging = Path(tmp)
        # Mirror the repository layout so the proof scripts keep their relative include paths.
        workspace = staging / HERE.relative_to(ROOT)
        workspace.mkdir(parents=True)
        src = staging / GOLD.parent.relative_to(ROOT)
        shutil.copytree(GOLD.parent, src)
        for name in ("check_equiv.ys", "check_mutant.ys", "md2_line.eqy"):
            shutil.copyfile(HERE / name, workspace / name)
        ok = run_checks(a, workspace, src / GOLD.name)
    sys.exit(0 if ok else 1)


def run_checks(a: argparse.Namespace, workspace: Path, gold_path: Path) -> bool:
    build = workspace / "build"
    build.mkdir()
    gold = gold_path.read_text(encoding="utf-8")
    if a.self:
        gate_text, what = make_gate(gold), "self (src/md2_line.v renamed, HAS_LCT=1)"
    elif a.proxy:
        gate_text, what = (HERE / "proxy" / "md2_line_hc_proxy.v").read_text(encoding="utf-8"), "proxy"
    else:
        gate_text, what = a.gate.read_text(encoding="utf-8"), str(a.gate)
    if not re.search(r"\bmodule\s+md2_line_hc\b", gate_text):
        sys.exit("gate must define module md2_line_hc")
    gate = build / "md2_line_hc.v"
    gate.write_text(gate_text, encoding="utf-8")
    logs = []
    ok = True

    log = build / "equiv.log"
    rc, _ = run([a.yosys, "-q", "-l", "build/equiv.log", "-s", "check_equiv.ys"],
                build / "equiv.stdout", workspace)
    text = log.read_text(encoding="utf-8")
    proven = rc == 0 and "Equivalence successfully proven" in text
    print(f"[{'PASS' if proven else 'FAIL'}] gold == gate ({what}): yosys exit {rc}; {summary(text)}")
    ok &= proven
    logs.append(log)

    for name, old, new in MUTANTS:
        if gold.count(old) != 1:
            print(f"[FAIL] mutant {name}: anchor text not found exactly once in src/md2_line.v")
            ok = False
            continue
        (build / "md2_line_mutant.v").write_text(rename_module(gold.replace(old, new), "md2_line_mutant"),
                                                 encoding="utf-8")
        log = build / f"mutant_{name}.log"
        rc, _ = run([a.yosys, "-q", "-l", str(log.relative_to(workspace)), "-s", "check_mutant.ys"],
                    build / f"mutant_{name}.stdout", workspace)
        text = log.read_text(encoding="utf-8")
        rejected = rc != 0 and re.search(r"ERROR: Found \d+ unproven \$equiv cells?", text) is not None
        print(f"[{'PASS' if rejected else 'FAIL'}] mutant {name} rejected: yosys exit {rc}; {summary(text)}")
        ok &= rejected
        logs.append(log)

    def eqy(tag):
        """Return the equivalence verdict and diagnostic for the current gate."""
        work = workspace / f"md2_line{tag}"
        setup = shutil.which("make") is None
        cmd = [a.eqy_bin, "-j", str(a.jobs), "-f", "-d", work.name]
        if setup:
            cmd.append("--setup")
        log = build / f"eqy{tag}.log"
        rc, out = run([*cmd, "md2_line.eqy"], log, workspace)
        logs.append(log)
        if not setup:
            return native_verdict(work, rc, out)
        # --setup: EQY stops after writing the partitions and records UNKNOWN (rc 0, expected).
        job = eqy_job_status(work)
        if rc != 0 or job != "UNKNOWN" or logged_done(out, "EQY", expected_job=work.name) != ("UNKNOWN", 0):
            return "ERROR", f"EQY --setup exit {rc}, job {job}; {summary(out)}"
        partitions_log = build / f"eqy{tag}_partitions.log"
        targets = eqy_targets(work)
        if not targets:
            return "ERROR", f"EQY --setup target/partition list mismatch in {work}"
        statuses = eqy_without_make(targets, a.jobs, partitions_log)
        logs.append(partitions_log)
        verdict = classify_partitions(statuses)
        detail = f"EQY setup + SBY: {statuses.count('PASS')}/{len(statuses)} partitions proved"
        if verdict == "FAIL":
            detail += f", {statuses.count('FAIL')} counterexample(s)"
        elif verdict == "ERROR":
            detail += f", results {sorted(set(statuses))}"
        failed = [t.parent.parent.name for t, s in zip(targets, statuses) if s != "PASS"]
        if failed:
            detail += f" [{', '.join(failed[:8])}{', ...' if len(failed) > 8 else ''}]"
        return verdict, detail

    if a.eqy:
        verdict, desc = eqy("")
        proved = verdict == "PASS"
        print(f"[{'PASS' if proved else 'FAIL'}] EQY gold == gate: {desc}")
        ok &= proved

    if a.eqy_negative:
        name, old, new = MUTANTS[0]
        gate.write_text(make_gate(gold.replace(old, new)), encoding="utf-8")
        verdict, desc = eqy("_negative")
        rejected = verdict == "FAIL"
        print(f"[{'PASS' if rejected else 'FAIL'}] EQY rejects gold vs mutant {name}: {desc}")
        ok &= rejected

    if a.log_dir:
        a.log_dir.mkdir(parents=True, exist_ok=True)
        tag = "self" if a.self else "proxy" if a.proxy else "gate"
        for l in logs:
            shutil.copy(l, a.log_dir / f"{tag}_{l.name}")
    print("ALL EXPECTATIONS MET" if ok else "HARNESS FAILURE")
    return ok


if __name__ == "__main__":
    main()
