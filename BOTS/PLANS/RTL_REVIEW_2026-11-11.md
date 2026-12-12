# Independent RTL review — 2026-11-11

Follow-up: the user subsequently authorized fixing the RTL. Both findings are addressed by D17 round-robin dispatch and strict probes; implementation, coordinated contract changes and fresh evidence are recorded in [RTL_FIX_2026-11-11.md](RTL_FIX_2026-11-11.md). The original review and its evidence below are retained as history.

User request: “while claude's out of usage: check its verilog that it makes sense”. Scope is review and reproduction, with no production RTL, toolchain, specification or test changes.

Baseline: the `main` branch has no commits; the project files are untracked. The reviewed RTL is identified by SHA-256 in `data/raw/codex_verilog_review_20261111_102238/source_hashes.json`. A subsequent hash comparison found no RTL changes during review. The source, SPEC and D11–D16 were reviewed, including the area refactors. A separate Luna reviewer inspected host SPI, register control, pointer service/landing and memory wrappers, then challenged the findings below. No concrete functional defect was found in those host/memory paths by source inspection; that is not a proof of correctness.

## P1: finite response bound is unsound under the specified fixed-priority scheduler

Locations: `code/rtl/md_core.v:170–181`, `code/host/metronome_tools/check.py:248–251`, and the guarantee in SPEC §10.4.

The RTL correctly implements SPEC §5's lowest-ready-engine priority. The checker nevertheless bounds dispatch interference by counting each other engine's longest burst once. A higher-priority engine can rearm before the waiting engine is dispatched, so this is not a conservative bound in general.

Concrete accepted program: engines 0 and 1 share core 0, use `ALWAYS`, and each execute a two-instruction loop ending in pause. Engine 2 shares that core, uses `NONE` plus host doorbell, and would write `0xA5` to `HOST.OUT` in a two-instruction burst. The checker accepts `.budget engine 2 cycles 7` and reports a seven-cycle response. In RTL simulation, engines 0 and 1 alternate indefinitely; engine 2 remains READY. Over a 200-cycle observation, dispatch counts are `[50, 50, 0]`, E2.STAT is `0x05`, and HOSTSTAT is `0x00`.

Evidence (RTL-simulated, cycle behaviour only):
- `starvation_v2.mas`, `reproduce_review_v2.py`, `starvation_v2_tb.v`, `starvation_v2.log` demonstrate the scheduling mechanism using initialized architectural state.
- `reproduce_starvation_pins.py`, `starvation_pins_tb.py`, `starvation_pins.log`, `starvation_pins.xml` reproduce it with ordinary SPI loading and a host doorbell, without internal writes. The simulation clock is 10 ns; this establishes logical cycle behaviour, not 60 MHz timing closure.
- An initial attempted budget of six cycles was correctly rejected; its input/script/log are retained separately as `reproduce_review.py`, `starvation.mas`, `starvation.log`.

Recommended resolution: preserve the specified priority policy and repair the toolchain's schedulability analysis, rejecting or explicitly declining finite latency guarantees for unbounded interference. At minimum handle `ALWAYS`; recurrent pin, flag and mailbox triggers also need treatment. Alternatively, fair arbitration requires a coordinated SPEC/model/RTL/toolchain decision. Do not silently change scheduling during a review. This is a contract/toolchain defect, not a mismatch between RTL and SPEC §5.

## P2: internal lockstep mismatches do not fail the test

Location: `code/tests/lockstep/lockstep_tb.py:111–124`.

With `LOCKSTEP_PROBE=1`, internal divergence increments `probe_bad` and logs an error, but the final assertion checks only pin-output mismatches. A divergence that has not reached a checked pin can therefore pass. Missing/unresolvable internal handles are also filtered out and should not be mistaken for verified state.

Evidence: `reproduce_probe_gap.py` creates a separate copy of the harness and injects a known `(1, 0)` mismatch into the probe dictionary. `probe_gap.log` shows three ERROR messages followed by PASS; `probe_gap.xml` has zero failures/errors. This mutation tests the harness control flow; it does not claim an actual RTL/model state divergence exists in the unmodified design.

Recommended resolution: when probes are requested, assert that no probe divergence occurred, retain mismatch details, and distinguish unavailable signals from verified signals. Ordinary output-only lockstep remains useful evidence for the pins it checks.

## Verification and limits

Evidence directory: `data/raw/codex_verilog_review_20261111_102238/`.

- `python code/md/gen.py --check`: exit 0 (`md_check.log`).
- `python -m pytest sim/reference code/host code/tests -q`: **545 passed, 10 skipped**, 162.48 s (`pytest.log`). The ten lockstep cases were skipped because their tool-availability marker was evaluated before RTL test collection amended PATH. The first attempt to dot-source `env.ps1` was blocked by the existing PowerShell execution policy; subsequent commands set the tool environment explicitly without changing that policy.
- All 13 formal proof/cover tasks passed. Their complete work directories were copied from this run's pytest temporary directory into `formal_*`; `formal_statuses.json` records their statuses.
- Directed RTL tests and Verilator `--lint-only -Wall` passed within that regression. An additional Icarus `-g2005 -Wall` compile exited 0 with no diagnostics (`iverilog_wall.log`).
- Yosys `hierarchy -check`, process lowering and `check -assert` passed with zero structural problems (`yosys_check_v2.log`, exact input `yosys_check_v2.ys`). This is a generic structural synthesis check with behavioural memories, not mapped area/timing or physical signoff. The initial wildcard invocation failed on Windows; its separate log is retained.
- Separate pin lockstep: **all ten cases passed**, including all seven directed/protocol cases and random_1/random_2/random_3. This brings the total to **555 unique existing tests passed** across the regression and separate lockstep checks. The first nine used `LOCKSTEP_PROBE=1` and `LOCKSTEP_TAG=codex_review`. Optional probe-enabled random_3 was deliberately stopped to finish its unchanged pin assertions with probes disabled. The final random_3 run used `LOCKSTEP_PROBE=0`, `LOCKSTEP_TAG=codex_review_final` and `-k random_3`: one passed, nine deselected, 66.44 s. Probe comparisons remain diagnostic under P2. `lockstep.log` and `lockstep_final.log` preserve the completed cases and final run; copied result XMLs and `lockstep_results.json` identify all ten passing cases. A short intermediate fast-run startup was also stopped to avoid repeating random_2, which finished just before the transition; `lockstep_remaining.log` and `lockstep_transition.txt` preserve that history. The interrupted commands' nonzero exits are deliberate cancellations, not RTL test failures.
- The slow first random case was investigated with a separate copied harness that writes progress every 10,000 cycles and disables probes (`diagnose_random.py`). Both the original first random case and the diagnostic completed successfully; the diagnostic matched pins for 111,944 cycles (`random_diagnostic.log`, `random_progress.xml`). No RTL/simulator hang was established. The parent pytest's 180-second faulthandler message is a diagnostic stack dump, not a test timeout/failure.

Tools: Python 3.12.10, pytest 9.2.0, cocotb 2.1.0, Icarus 14-devel, Verilator 5.053, Yosys 0.70 (exact reported versions in `versions.txt`). No remote jobs, paid resources, silicon measurements, new physical signoff or gate-level simulation were performed. Existing physical-flow ledger results were read as context only. This review does not establish SRAM macro power integrity, DRC/LVS completion, or timing closure at 60 MHz.
