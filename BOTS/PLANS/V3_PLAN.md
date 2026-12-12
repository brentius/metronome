# v3.0 implementation plan (2026-11-16)

Source: [V3_RIVAL_IDEAS.md](V3_RIVAL_IDEAS.md). User instruction 2026-11-16: "take V3_RIVAL_IDEAS.md and implement it for metronome-v3.0". This authorizes the §3a RTL bundle on a separate branch (the plan's own process rule) while r4b on `metronome-v2.0` stays the fallback.

**Branch and baseline.** `metronome-v3.0` created from `metronome-v2.0` HEAD e8f669f with the verified-but-uncommitted v2 working tree carried over (460/460 software, 105/105 compiled RTL/GL/SDF, SCORE_SPEED_20261116). That tree is snapshotted without committing as `refs/v3-baseline/20261116` = `7a8bdb9de5c45fca0859e6190cdf7e954dc25c72` (`git stash create`), so v3 deltas are diffable: `git diff refs/v3-baseline/20261116`. Nothing is committed or pushed.

**Hard rules for all tracks.** IHP 130 nm / 8x4 tiles / pins / 60 MHz unchanged. With every new v3 feature disabled (reset state), behaviour must be cycle-identical to v2: all existing compiled images and lockstep scenarios still pass. Model first, then RTL. Paid compute (Runpod physical flow) is NOT authorized by this plan; physical re-closure waits for the user's go. Local simulation: focused runs only, no long full regressions in parallel.

## Tracks and ownership

| Track | Items | Owns | Model |
|---|---|---|---|
| A, RTL bundle | §3a 1-4: live-pin input, execution digest (MISR), debug freeze/step/readback, edge capture; §7.6 model-side load-contract flag | `src/`, `code/md2/`, `sim/reference/metronome2/`, `wiki/SPEC_V2.md` (v3 section), `wiki/ISA_TABLES_V2.md`, `code/tests/lockstep_v2/`, `code/tests/rtl_v2/`, `code/tests/md2/`, `code/tests/formal/` (new v3 files), `sim/numerics/v3_area/` | Opus, medium |
| B, score library | §7.1 breadth (WS2812, 1-Wire, SpaceWire, HDLC, QSPI, SPI/I2C target, JTAG/SWD), §7.3 personalities, §7.8 does/does-not table | `code/score/lib/`, `code/score/examples/`, `code/tests/score_lib/`, `wiki/PROTOCOL_LIBRARY.md` | Sonnet |
| C, compiler | §2.3 listener projection + arbitration loss, §2.6 autobaud (plan B, host-assisted) | `code/scorec/`, `code/tests/scorec/` (new files), `code/host2/autobaud/` | Sonnet |
| D, verification and write-up | §7.4 compiled-program BMC, §7.9 exhaustive single-instruction sweep, §2.9 CDC netlist check, §7.5 evidence-kind report, §7.6 host-loader contract, §2.9 requirement-to-evidence map | `code/tests/formal_programs/`, `code/tests/isa_sweep/`, `code/flow/cdc/`, `code/host2/metronome2_tools/loader*.py` (new), `wiki/EVIDENCE.md` | Sonnet |

Deferred, with reasons: §7.2a HardCaml (no OCaml toolchain installed locally); §7.2b Verilog-FSM importer (rejected unless 2a cheap); §7.7 explorer page (built late from finished artefacts); §5 FPGA (no board; needs hardware); gate-level power (needs post-route netlist of v3); physical re-closure (paid compute, needs authorization).

## Status

See STATUS.md current handoff.
