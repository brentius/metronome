# Shared rules for all roles

Root `AGENTS.md` comes first. The user's newer instructions and current repository evidence outrank older plans.

1. **Context first.** Read relevant source, `BOTS/PLANS/README.md` routing, the applicable plan and recent changes before editing. Preserve unrelated work.
2. **Evidence classes.** Label every number: verified against the reference model, RTL-simulated, synthesized/precheck-passed, measured on hardware, calculated, estimated, assumed, literature-derived. Give units, clock frequency, tool and PDK versions, revision and limitations.
3. **Raw data is immutable.** Logs, reports and run directories go to `data/raw/<topic>_<stamp>/` unchanged. Derived results go to `data/processed/` with the parameters that made them. Keep failures.
4. **Proportionate verification.** Run the relevant tests, lint (Verilator `-Wall`) and the reference comparison; record commands and results including failures. A passing bench or clean precheck does not prove silicon behaviour or 60 MHz closure.
5. **Interface discipline.** Encoding, port map, pin map, host protocol and program-image changes are coordinated across RTL, toolchain, reference model and docs, and recorded in `BOTS/PLANS/DECISIONS.md`.
6. **Tools.** Local: OSS CAD Suite 2026-10-22 at `C:\Users\b_yee23\tools\oss-cad-suite` (Icarus 14-devel, Yosys 0.70, sby, Verilator 5.053 lint only, needs `VERILATOR_ROOT`); source `code/tools/env.sh` (Git Bash) or `code/tools/env.ps1`. Python 3.12, cocotb 2.1. Git Bash blocks `tar`, `find`, `timeout`, `curl`: use Python or PowerShell. Remote: `BOTS/PLANS/RUNPOD.md` (HTTPS only, no SSH).
7. **Status ownership.** During parallel work return status in your handoff; the orchestrator owns `STATUS.md`.
8. **Handoff.** Completed work; changed files; evidence (commands, logs, paths); assumptions and decisions; open issues; recommended next action.
