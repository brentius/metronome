# Metronome Lean verification implementation plan

Baseline `metronome-v4.0` at `b7b40687cc26419bed64a25c467ed91be65f28a9`. Preserve the existing lockstep and transcription work. The initial proof boundary is the two configuration instances in `src/project.v` around lines 132–156 and the bank-port rules in `wiki/SPEC_V2.md` §13.1.

Use core Lean and Lake 4.35.0. Build a reusable deterministic trace/invariant module and a configuration transition specified by host priority and a staged write. Prove spacing, priority, bounded host service and stage capture over the model. Cover arbitrary initial unreset payloads, sampled reset, a busy bank, and contending core traffic. The host conservation premise is no adjacent host strobes; the RTL port proof does not assume it.

Use Yosys `proc; opt_clean` JSON for the actual arbiter and stage, verifying their chip-top clock/reset, feedback, output and bank connections. Translate only the supported cell shapes and fail for mismatches. Generate an equation witness for current RTL at verification time. Prove full one-step equality by Boolean case splits and kernel reduction, lifting it to traces by induction. The translation and Yosys elaboration are trusted, and latch timing, physical SRAM/I/O and the rest of the top remain separate proof targets.

- [x] Write the Lean RTL acceptance theorem and exercise its missing implementation failure.
- [x] Implement the specification, invariant and trace proofs and check with Lake.
- [x] Implement Yosys JSON extraction, prove baseline equivalence and exercise HDL mutations for spacing, priority, held payload, stage capture and feedback wiring.
- [x] Extend the extraction to the host `wr`/`bitc` cone, prove the one-step write/counter facts, lift them to sampled traces, and discharge `Config.SpacedHost` through the exact chip-top `h_wr & in_cfg & cfg_address_is_live` filter. Add host gate/counter and top-filter mutations.
- [x] Run the existing Yosys configuration induction and relevant Icarus lockstep, document commands and trust boundary, preserve logs and update the local handoff.
- [x] Close the opaque host/core configuration address decode: prove both actual elaborated decode sites equal an implemented, non-zero bank-mask byte at the full window offset for every 16-bit address, tie the arbiter address buses to that offset, add boundary witnesses and decoder/mask/wiring mutations.

## Address decode result (2026-11-18)

Baseline RTL snapshot SHA-256 `434c6ae6e52b85991f0be864394e5c93382f4aa239c9302ae0ef91d19dab2b3b`.
`python code/tests/lean/verify.py --mutations` accepted the baseline and
rejected all 13 planted changes at the intended layer: the nine earlier
configuration/host cases plus a permissive line decode, a core-only
address-bit swap, a non-live bank byte that gains a latch, and a core arbiter
address wiring change. The canonical run covered 14 cases (baseline plus 13
mutations) and exited 0; a separate baseline-only run recorded `EXIT=0`. The
wrapper-written `case_count` line in `run_status.txt` undercounts (13 cases,
baseline plus 12); the raw file is preserved and the corrected count is
recorded in `data/processed/lean_decode_v4_20261118/RECONCILIATION.md`. The
selected pytest rerun passed 25 tests (23 v4 cycle-model,
`v4_config_write`, `spi_target`); `pytest_v4_model.log` and
`pytest_lockstep.log` hold the split runs and `gen_rtl_tables.log` the
`--check` result.

**Statement.** For every `a : BitVec 16`, `Decode.rtlHostQual a` (the translated
`in_cfg & cfg_address_is_live(ha)`) and `Decode.rtlCoreLive a` (the translated
`cw_is_cfg`) equal `Decode.specLive a = inWindow a && maskLive a`. Kernel
`decide` proves the 42 maximal non-zero runs are exactly the 284 non-zero bytes
of the 480-byte mask and that each `liveBytes` flag is the corresponding
`MASK` byte being non-zero. `maskLive = byteFlag` and the two RTL equalities
use `bv_decide`. Boundary facts: first live `0x2000`, last live `0x21d7`,
hole `0x201d`, partial `0x20d0 = 0x03`, `0x21df` inside `in_cfg` but mask-zero,
`0x21e0` out of window, `0x1fff` wrapped. The core's low nine bits and the
host's `a_cfg[8:0]` are checked as the arbiter addresses; `offset_fits_nine`
shows the full 16-bit offset is below 512, so the nine-bit value carries it.

**Source and checks.** `CFG_LO` comes from the elaborated `a_cfg = ha - CFG_LO`
subtraction, the span from the `in_cfg` comparison, and `MASK` from the
specialized `u_cfg` module. The adapter checks every bank byte: non-zero bytes
have one `we1`-enabled clock gate with an `addr1`-only select and exactly their
masked latch set, each latch has the expected data/output/reset/gate nets, zero
bits and bytes are tied to zero, and zero bytes have no gate or latch. The
gate's comparator is checked by its dependency set, not by a Boolean
equivalence proof. It checks `host_addr =
a_cfg[8:0]`, `core_addr = cw_pending_addr[8:0]`, `core_valid` contains
`cw_is_cfg`, and the window is nine-bit aligned and at most 512 bytes.

**Trust.** The `bv_decide` theorems (two full-address equalities,
interval/flag equivalence, offset bound) use Lean's native LRAT certificate
checker; `#print axioms` shows the per-theorem native certificate axiom and the
runner rejects `sorryAx`. Everything else in the cut
is kernel reduction plus the existing Yosys/RTLIL adapter trust.

**Scope.** Address decode, implemented bank bits and the connected offset are
covered. Payload content, latch visibility and timing, SPI framing, the core
pending-write queue and physical timing remain separate obligations. Evidence:
`data/raw/lean_decode_v4_20261118/` (`proof/` canonical, `verify_stdout.log`,
model/lockstep logs).

## Host cone result (2026-11-18)

Baseline RTL snapshot SHA-256 `434c6ae6e52b85991f0be864394e5c93382f4aa239c9302ae0ef91d19dab2b3b`.
`python code/tests/lean/verify.py --mutations` accepted the baseline and
rejected all nine planted changes at the intended layer: five configuration
equivalence cases, the broken feedback wiring, the host write gate, the host
counter clear, and the chip-top host-valid OR bypass. The selected pytest
rerun passed 25 tests (23 v4 cycle-model, `v4_config_write` and `spi_target`).
Evidence is in `data/raw/lean_host_v4_20261118/` (`proof_final2/` canonical,
`proof/` is the interrupted cold-start attempt). The host cut treats `st` and
`is_rd` as free per-cycle inputs; SPI pin timing, byte framing, address decode
and payload content, synchroniser analog behaviour and physical timing remain
outside it.
