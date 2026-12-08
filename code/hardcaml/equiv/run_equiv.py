"""Run the md2_line equivalence harness (Yosys equiv_* and optionally EQY) with negative controls.

    python run_equiv.py --gate PATH      prove src/md2_line.v == PATH (module md2_line_hc)
    python run_equiv.py --self           smoke check: gate = src/md2_line.v renamed to md2_line_hc
    python run_equiv.py --proxy          gate = proxy/md2_line_hc_proxy.v (hand transcription of
                                         lib/md2_line.ml, Hardcaml naming style; not Hardcaml output)

Options: --eqy (also run eqy -f md2_line.eqy), --eqy-negative (require a counterexample for the
first mutant), --log-dir DIR (copy logs), --yosys/--eqy-bin PATH, --jobs N (parallel partitions).

All formal checks use HAS_LCT=1. Where `make` is missing (native Windows), EQY generates the
partitions in setup mode and the runner invokes SBY directly on each generated proof configuration.

Steps, all from this directory (code/hardcaml/equiv):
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
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GOLD = ROOT / "src" / "md2_line.v"
BUILD = HERE / "build"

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


def run(cmd, log: Path) -> tuple[int, str]:
    p = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
    out = p.stdout + p.stderr
    log.write_text(out, encoding="utf-8")
    return p.returncode, out


def summary(out: str) -> str:
    keep = [l.strip() for l in out.splitlines()
            if "Found " in l and "$equiv" in l or "Equivalence successfully proven" in l
            or "Unproven $equiv" in l or "ERROR" in l or "DONE (" in l or "Proved" in l
            or "proved designs equivalent" in l or "partitions not proven" in l]
    return " | ".join(dict.fromkeys(keep))[:400]


def eqy_targets(work: Path) -> list[Path]:
    targets = work / "summary_targets.list"
    if not targets.exists():
        return []
    return [work / line for line in targets.read_text(encoding="utf-8").splitlines() if line]


def read_status(path: Path) -> str:
    fields = path.read_text(encoding="utf-8").split() if path.exists() else []
    return fields[0] if fields else "ERROR"


def eqy_without_make(targets: list[Path], jobs: int, log: Path) -> list[str]:
    """Run the single SBY strategy specified by md2_line.eqy for each EQY partition."""
    from concurrent.futures import ThreadPoolExecutor

    def one(target: Path) -> tuple[str, str]:
        strategy = target.parent
        partition = strategy.parent.name
        config = f"{partition}.sby"
        process = subprocess.run(["sby", "-f", config], cwd=strategy, capture_output=True, text=True)
        status = read_status(strategy / partition / "status") if process.returncode == 0 else "ERROR"
        return status, f"{status:8s} {partition}\n{process.stdout}{process.stderr}"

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

    BUILD.mkdir(exist_ok=True)
    gold = GOLD.read_text(encoding="utf-8")
    if a.self:
        gate_text, what = make_gate(gold), "self (src/md2_line.v renamed, HAS_LCT=1)"
    elif a.proxy:
        gate_text, what = (HERE / "proxy" / "md2_line_hc_proxy.v").read_text(encoding="utf-8"), "proxy"
    else:
        gate_text, what = a.gate.read_text(encoding="utf-8"), str(a.gate)
    if not re.search(r"\bmodule\s+md2_line_hc\b", gate_text):
        sys.exit("gate must define module md2_line_hc")
    (BUILD / "md2_line_hc.v").write_text(gate_text, encoding="utf-8")
    logs = []
    ok = True

    rc, out = run([a.yosys, "-q", "-l", "build/equiv.log", "-s", "check_equiv.ys"], BUILD / "equiv.stdout")
    proven = rc == 0 and "Equivalence successfully proven" in (BUILD / "equiv.log").read_text(encoding="utf-8")
    print(f"[{'PASS' if proven else 'FAIL'}] gold == gate ({what}): yosys exit {rc}; "
          f"{summary((BUILD / 'equiv.log').read_text(encoding='utf-8'))}")
    ok &= proven
    logs += [BUILD / "equiv.log"]

    for name, old, new in MUTANTS:
        if gold.count(old) != 1:
            print(f"[FAIL] mutant {name}: anchor text not found exactly once in src/md2_line.v")
            ok = False
            continue
        (BUILD / "md2_line_mutant.v").write_text(rename_module(gold.replace(old, new), "md2_line_mutant"),
                                                 encoding="utf-8")
        log = BUILD / f"mutant_{name}.log"
        rc, out = run([a.yosys, "-q", "-l", str(log.relative_to(HERE)), "-s", "check_mutant.ys"],
                      BUILD / f"mutant_{name}.stdout")
        text = log.read_text(encoding="utf-8")
        rejected = rc != 0 and re.search(r"ERROR: Found \d+ unproven \$equiv cells?", text) is not None
        print(f"[{'PASS' if rejected else 'FAIL'}] mutant {name} rejected: yosys exit {rc}; {summary(text)}")
        ok &= rejected
        logs.append(log)

    def eqy(tag):
        """Return the equivalence verdict and diagnostic for the current gate."""
        work = HERE / f"md2_line{tag}"
        setup = shutil.which("make") is None
        cmd = [a.eqy_bin, "-j", str(a.jobs), "-f", "-d", work.name]
        if setup:
            cmd.append("--setup")
        log = BUILD / f"eqy{tag}.log"
        rc, out = run([*cmd, "md2_line.eqy"], log)
        logs.append(log)
        status = read_status(work / "status")
        if setup and rc == 0:
            partitions_log = BUILD / f"eqy{tag}_partitions.log"
            statuses = eqy_without_make(eqy_targets(work), a.jobs, partitions_log)
            logs.append(partitions_log)
            detail = f"{statuses.count('PASS')}/{len(statuses)} partitions proved"
            if statuses and all(s == "PASS" for s in statuses):
                return "PASS", f"EQY setup + SBY: {detail}"
            if "FAIL" in statuses and set(statuses) <= {"PASS", "FAIL"}:
                return "FAIL", f"EQY setup + SBY: {detail}, {statuses.count('FAIL')} counterexample(s)"
            return "ERROR", f"EQY setup + SBY: {detail}, results {sorted(set(statuses))}"
        verdict = "ERROR"
        if rc == 0 and status == "PASS":
            verdict = "PASS"
        elif status == "FAIL":
            statuses = {read_status(target) for target in eqy_targets(work)}
            if "FAIL" in statuses and statuses <= {"PASS", "FAIL"}:
                verdict = "FAIL"
        return verdict, f"EQY exit {rc}, status {status}; {summary(out)}"

    if a.eqy:
        verdict, desc = eqy("")
        proved = verdict == "PASS"
        print(f"[{'PASS' if proved else 'FAIL'}] EQY gold == gate: {desc}")
        ok &= proved

    if a.eqy_negative:
        name, old, new = MUTANTS[0]
        (BUILD / "md2_line_hc.v").write_text(make_gate(gold.replace(old, new)), encoding="utf-8")
        verdict, desc = eqy("_negative")
        rejected = verdict == "FAIL"
        print(f"[{'PASS' if rejected else 'FAIL'}] EQY rejects gold vs mutant {name}: {desc}")
        ok &= rejected
        (BUILD / "md2_line_hc.v").write_text(gate_text, encoding="utf-8")

    if a.log_dir:
        a.log_dir.mkdir(parents=True, exist_ok=True)
        tag = "self" if a.self else "proxy" if a.proxy else "gate"
        for l in logs:
            shutil.copy(l, a.log_dir / f"{tag}_{l.name}")
    print("ALL EXPECTATIONS MET" if ok else "HARNESS FAILURE")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
