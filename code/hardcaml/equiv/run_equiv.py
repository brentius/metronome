"""Run the md2_line equivalence harness (Yosys equiv_* and optionally EQY) with negative controls.

    python run_equiv.py --gate PATH      prove src/md2_line.v == PATH (module md2_line_hc)
    python run_equiv.py --self           smoke check: gate = src/md2_line.v renamed to md2_line_hc
    python run_equiv.py --proxy          gate = proxy/md2_line_hc_proxy.v (hand transcription of
                                         lib/md2_line.ml, Hardcaml naming style; not Hardcaml output)

Options: --eqy (also run eqy -f md2_line.eqy), --eqy-negative (EQY on gold vs the first mutant, which
must fail), --log-dir DIR (copy logs), --yosys/--eqy-bin PATH,
--jobs N (parallel partitions for the no-make fallback below).

EQY dispatches its partitions with `make`. Where `make` is missing (native Windows), the fallback
runs each partition's generated strategies/*/sby/run.sh with bash and reads its status file, which is
what the generated strategies.mk would do.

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
    ("tapmiss_clear_bit", "tapmiss <= miss_ev | (tapmiss & ~(h_stat_we & h_d[0]));",
     "tapmiss <= miss_ev | (tapmiss & ~(h_stat_we & h_d[1]));"),
    ("inwin_wrap_and", "((ph >= c_wlo) || (ph <= c_whi))", "((ph >= c_wlo) && (ph <= c_whi))"),
    ("move_over_host_run", "wire        run_f = h_ctl_we ? h_d[0] : run_c;",
     "wire        run_f = ctl_we ? ctl_d[0] : (h_ctl_we ? h_d[0] : run_c);"),
    ("no_d28_start_commit", "if (beat | starting) committed <= staged_n;", "if (beat) committed <= staged_n;"),
    ("held_ignores_frz", "if (!frz) held <= hold;", "held <= hold;"),
    ("follower_sync_kept_on_wrap", "sp <= beat ? 1'b1 : (wrap ? 1'b0 : sp);", "sp <= beat ? 1'b1 : sp;"),
]


def rename_module(text: str, new: str) -> str:
    out, n = re.subn(r"\bmodule\s+md2_line\b", f"module {new}", text, count=1)
    assert n == 1, "module md2_line not found"
    return out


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


def eqy_without_make(work: Path, jobs: int, log: Path) -> tuple[bool, str]:
    """Run every partition target of EQY's strategies.mk (bash run.sh per partition)."""
    from concurrent.futures import ThreadPoolExecutor
    mk = (work / "strategies.mk").read_text(encoding="utf-8")
    dirs = re.findall(r'cd (strategies/[^;"]+/sby); source run.sh', mk)
    bash = shutil.which("bash") or "bash"

    def one(d):
        p = subprocess.run([bash, "-c", f"cd {d}; source run.sh"], cwd=work, capture_output=True, text=True)
        st = (work / d / "status").read_text().strip() if (work / d / "status").exists() else "ERROR"
        return d, st, (p.stdout + p.stderr).strip()

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        res = list(ex.map(one, dirs))
    bad = [r for r in res if r[1] != "PASS"]
    lines = [f"{st:8s} {d}  {msg.splitlines()[0] if msg else ''}" for d, st, msg in res]
    tail = (f"* Successfully proved designs equivalent ({len(res)} partitions)" if res and not bad
            else f"* {len(bad)} of {len(res)} partitions not proven")
    log.write_text("\n".join(lines + [tail]) + "\n", encoding="utf-8")
    return bool(res) and not bad, tail


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--gate", type=Path)
    g.add_argument("--self", action="store_true")
    g.add_argument("--proxy", action="store_true")
    ap.add_argument("--eqy", action="store_true")
    ap.add_argument("--eqy-negative", action="store_true",
                    help="also run EQY with the first mutant as the gate; it must not be proven")
    ap.add_argument("--log-dir", type=Path)
    ap.add_argument("--yosys", default="yosys")
    ap.add_argument("--eqy-bin", default="eqy")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    a = ap.parse_args()

    BUILD.mkdir(exist_ok=True)
    gold = GOLD.read_text(encoding="utf-8")
    if a.self:
        gate_text, what = rename_module(gold, "md2_line_hc"), "self (src/md2_line.v renamed)"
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
        rejected = rc != 0 and "unproven" in text.lower()
        print(f"[{'PASS' if rejected else 'FAIL'}] mutant {name} rejected: yosys exit {rc}; {summary(text)}")
        ok &= rejected
        logs.append(log)

    def eqy(tag):
        """Run EQY on the current build/md2_line_hc.v; returns (proved, description)."""
        work = HERE / "md2_line"
        if work.exists():
            shutil.rmtree(work)
        rc, out = run([a.eqy_bin, "-j", str(a.jobs), "-f", "md2_line.eqy"], BUILD / f"eqy{tag}.log")
        status = (work / "status").read_text().strip() if (work / "status").exists() else "?"
        proved = rc == 0 and status.startswith("PASS")
        how = "eqy"
        logs.append(BUILD / f"eqy{tag}.log")
        if not proved and shutil.which("make") is None and (work / "strategies.mk").exists():
            proved, out = eqy_without_make(work, a.jobs, BUILD / f"eqy{tag}_partitions.log")
            status, how = ("PASS" if proved else "FAIL"), "eqy partitions via bash (no make)"
            logs.append(BUILD / f"eqy{tag}_partitions.log")
        return proved, f"{how}: exit {rc}, status {status!r}; {summary(out)}"

    if a.eqy:
        proved, desc = eqy("")
        print(f"[{'PASS' if proved else 'FAIL'}] EQY gold == gate: {desc}")
        ok &= proved

    if a.eqy_negative:
        name, old, new = MUTANTS[0]
        (BUILD / "md2_line_hc.v").write_text(rename_module(gold.replace(old, new), "md2_line_hc"), encoding="utf-8")
        proved, desc = eqy("_negative")
        print(f"[{'PASS' if not proved else 'FAIL'}] EQY rejects gold vs mutant {name}: {desc}")
        ok &= not proved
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
