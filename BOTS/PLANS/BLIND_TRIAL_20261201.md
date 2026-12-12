# Metronome v4 baseline and blind protocol trial

The user approved a local release candidate and a six-case reprogrammability trial. The source starts from 1b9257d plus the verified overnight firmware and Lean E2E work. Keep the original checkout and its index intact. Build the baseline from a separate checkout, identify it by commit and compare its implementation and flow inputs with the archived sign-off inputs. This task runs locally and preserves existing physical evidence.

1. Freeze the reviewed source in an isolated checkout and record the normalized source and archive comparison. Run a clean Lean build and the host, toolchain and v4 demo regressions.
2. A DeepSeek author receives generic pin, clock and trial requirements, with explicit instructions to use no tools or project files. Preserve the complete output, the private Python oracle, and the public specs before revealing any spec. Check that the oracle rejects idle on positives and accepts idle on negatives. Record author access as observed from tool activity.
3. Give fresh implementers the public specs and published programming docs and enforce one owner per case. Keep the oracle and held-out waveform values private. Record wall time until the first accepted pin result, toolchain usage, retries and any unresolved results. No RTL or compiler changes are part of the trial.
4. Load candidate programs over SPI on the cycle model and full RTL. Check wire behavior with the frozen oracle and compare RTL/model output pins. Run gate-level finalists if the routed netlist and cell models are locally available. Write a compact evidence report with all six outcomes, then update the current handoff.

## Frozen baseline and fixtures

The local tag `metronome-v4-blind-baseline-20261201` points at
`c5faf3a3b96419b9e04efeb7e6d4a157d80a343b` in the sibling worktree
`metronome-v4-blind-20261201`. The normalized archive comparison and the
audit found identical flow and hardware inputs apart from a pair of unused
local parameters removed from `project.v`. The precheck and GDS results are
archived. The v4 routed netlist and GDS themselves are outside the local
bundle. The original checkout and its staged changes remain intact.

The verified review snapshots, public challenge file and private oracle
are under `data/raw/blind_trial_20261201/`. The author had zero observed
tool calls. Before the public handoff, the coordinator moved one repeated
C4 pulse earlier so a device can observe it before the earliest permissible
reply. The authored version is retained. The frozen oracle has 12 positive
and 11 negative vectors, each checked against a nominal reference output
and an output mutation before the implementers were dispatched.

The case acceptance rule was set before reveal. A complete pass requires
all held-out wire assertions on both the cycle model and full RTL, zero
post-reset pin mismatches, no runtime hardware timing or memory flags,
and a passing documented assembler checker. Every partial outcome is
reported separately. Time to a held-out pass measures elapsed wall time
from the implementation brief, including scheduling and simulation.

## Result

The six candidate images were scored on all 23 vectors. Four cases
cleared every gate. The model and RTL passed 21 wire checks with zero
port mismatches across 3,127,236 post-reset clocks. The pulse-width
decoder missed its valid replies and the external-clock receiver raised
`TAPMISS` with correct pin behavior. The clock reports in the evidence
distinguish implementation handoff from the later resumed scoring run.
The fresh Lean build finished after resuming the same build artifacts,
with 321 jobs and exit code 0. See the [trial report](../../data/processed/blind_trial_20261201/report.md)
and the local replay branch `trial/v4-blind-results-20261201`.
