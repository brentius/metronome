# Context index

Read this first, then only the records the task needs. Newer dated evidence and current source win over older plans.

- **Metronome v5 (active, 2026-12-07, branch `metronome-v5.0`)** — [v5 plan and normative delta](V5_PLAN_20261207.md). TMMASK, MOD2, direct stream TX/RX/duplex and loadable line-coding tables (D51–D55); 2,468 latch bits, v4-compatible at reset. Model and tables verified; RTL pending.

- **Competitive push (active, 2026-12-07)** — [competitive push plan](COMPETITIVE_PUSH_20261207.md). Non-RTL roadmap vs. Nuntius and Wirelingo; active Item 2 (`sigrok-cli`, OpenOCD live JTAG co-sim, Hardcaml `md2_line` twin) and Item 4 (`scorec` C2/C4/C5 gap closures, adversarial multi-protocol on-chip learner, 3-protocol concurrent hub). Lean/ASIClib formalization and potential v5 RTL staged separately.

- **Protocol expansion (2026-12-01)** — [50-family pin campaign plan](PROTOCOL_EXPANSION_20261201.md). Per-example wire contracts and run commands live in [the campaign README](../../code/tests/protocol_campaign/README.md).

- **Frozen v4 and blind protocol trial (2026-12-01)** — [trial plan and handoff](BLIND_TRIAL_20261201.md). Local baseline `c5faf3a`, six independently specified protocols, 23 held-out vectors.

- **Overnight competition demos (verified 2026-11-30)** — [Manchester learning, UART to SPI bridging, and a Lean execution digest](OVERNIGHT_DEMOS_20261130.md). See [STATUS.md](STATUS.md) for verification and the board handoff.

- **Lean end-to-end program theorems (in progress, 2026-11-26):** [LEAN_E2E_PLAN.md](LEAN_E2E_PLAN.md). Transfer theorem with machine-side premises, generic `protocol_sound` checker, UART TX instance; workspace cleanup. DeepSeek delegates A/B/C.

- **Score failure/speed iteration (completed, 2026-11-16):** [SCORE_SPEED_20261116.md](SCORE_SPEED_20261116.md), current STATUS and `data/processed/score_speed_20261116/report.md`. 460 software tests and 105 compiled RTL/gate/three-corner SDF runs passed; 42-point current sweep has zero runtime failures. I2C controller stress 2 -> 3.75 MHz at fixed 60 MHz. Exact evidence archived/hash-verified; pod kv4n1bj0al3nw5 stopped.

- **Broad v2 protocol campaign (completed, 2026-11-15):** [V2_PROTOCOL_CAMPAIGN_20261115.md](V2_PROTOCOL_CAMPAIGN_20261115.md), current STATUS, `data/processed/v2_protocol_campaign_20261115/report.md`.75/75 RTL/GL/three-corner SDF wire-demonstration cases plus13/13 baseline; fresh OpenROAD setup/hold replay. Exact evidence downloaded/hash-verified; new pod go25bruq6613az stopped, volume retained. Endpoint/SDF limits explicit.

- **Full-v2 iterative physical closure (completed, 2026-11-13):** [V2_OVERNIGHT_20261112.md](V2_OVERNIGHT_20261112.md) and current STATUS. r4b passed all defined qualification gates13:55:02UTC. All attempts/native/source/driver history archived on retained volume `tjy64mfk8b`; user requested only r4b downloaded, verified. Pod `oz7bcyatxzj79y` stopped/verified EXITED; both scheduled controllers disabled. SDF limits/no v2 formal/hardware remain explicit.

- **Resume:** [STATUS.md](STATUS.md) current handoff at the top; [DECISIONS.md](DECISIONS.md) for interface and design decisions (D-numbers).
- **CI pipeline validated (2026-11-11):** required RTL/GDS/precheck/GL gates passed on small template smoke commit a235fd6, branch `ci/pipeline-smoke-20261111`. Evidence: `data/raw/pipeline_smoke_a235fd6_20261111T2351/`; derived summary in `data/processed/`. Optional viewer deployment failed because Pages is disabled. This is pipeline proof, not Metronome hardware signoff. Root README remains user-owned and empty.
- **What we are building:** `wiki/ARCHITECTURE.md` (rationale), `wiki/SPEC.md` (normative v1 semantics), `wiki/SPEC_V2.md` (normative v2 semantics, D25; tables and host map in `code/md2/`, `wiki/ISA_TABLES_V2.md`), `code/md/machine.py` (numbers; `python code/md/gen.py` regenerates `src/md_defs.vh`, `code/md/machine.json`, `wiki/ISA_TABLES.md`).
- **v2.0 design (approved baseline U4, revised D21/U9):** [V2_DESIGN.md](V2_DESIGN.md). Build step 1 in progress (2026-11-12): [V2_STEP1_PLAN.md](V2_STEP1_PLAN.md); v2 tables in `code/md2/` (D22); sizing RTL and area in `sim/numerics/v2_sizing/`; latch bank TT flow run on branch `sizing/latch-bank-20261112`.
- **v3.0 implementation and physical campaign (completed within defined scope, 2026-11-16, branch `metronome-v3.0`):** [V3_PLAN.md](V3_PLAN.md), current STATUS, `data/processed/v3/physical_r1_20261116/report.md`. Physical stages passed,205 gate/SDF/Score/protocol cases; software retains one documented HDLC G6 xfail/failed strict aggregate. Final ns-accel-style images and full4491-file archive downloaded/hash-verified; pod EXITED. Tracks/deferrals and D38-D46 remain explicit; no push/merge/submission.
- **v4 on-chip inference and board bring-up (2026-11-18):** [V4_PLAN.md](V4_PLAN.md), current STATUS and RUNPOD. The centralized v4 build passed extracted timing and precheck at 60 MHz. The 476-word resident UART demo now has a host image export and a model-verified board recipe. Physical probes are archived and the pod is stopped. Sections 8–9 record the selected build and remaining work.
- **v3 candidates from rival entries (proposal, 2026-11-14):** [V3_RIVAL_IDEAS.md](V3_RIVAL_IDEAS.md): software/compiler items, a ~7-12k µm² RTL bundle gated on r4b submission, rejects, FPGA evidence. Rival scan evidence in `data/raw/competitor_scan_20261113/`.
- **Lean machine-level spec (2026-11-20):** [LEAN_MACHINE_SPEC_PLAN.md](LEAN_MACHINE_SPEC_PLAN.md): whole-chip executable Lean spec of SPEC_V2 part B, checked 1:1 by clause trace, generated tables and per-cycle lockstep against the Python model.
- **Lean verification (2026-11-18):** [LEAN_VERIFICATION_PLAN.md](LEAN_VERIFICATION_PLAN.md), the Lean checkpoint in STATUS and the [runnable proof guide](../../code/tests/lean/README.md). The first proof covers the v4 configuration arbiter and write stage.
- **Work plan and build order:** [PLAN.md](PLAN.md).
- **Remote compute:** [RUNPOD.md](RUNPOD.md): pod, volume, HTTPS access, flow scripts, spend.
- **Physical iterations:** [HARDEN_LEDGER.md](HARDEN_LEDGER.md): gates, per-run tag/delta/result/diagnosis/ruling, checkpoint-variant tooling.
- **Independent RTL review (2026-11-11):** [RTL_REVIEW_2026-11-11.md](RTL_REVIEW_2026-11-11.md): scheduler/checker latency counterexample, internal-probe test gap, and fresh verification evidence.
- **RTL fixes (2026-11-11):** [RTL_FIX_2026-11-11.md](RTL_FIX_2026-11-11.md): D17 round-robin dispatch, strict probes, red/green regressions, formal and integration evidence.
- **Roles for delegation:** `BOTS/AGENTS/README.md`.
