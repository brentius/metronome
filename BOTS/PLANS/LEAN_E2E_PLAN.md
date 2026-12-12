# Lean end-to-end program theorems (started 2026-11-26)

User request (2026-11-26): clean up the Lean workspace, then build an end-to-end theorem for a real
program, generalised as far as is honest ("works for any protocol"). Run autonomously with DeepSeek
V4.1 Flash delegates (`opencode-go/deepseek-v4.1-flash`, variant high). Baseline `metronome-v4.0` at `1b9257d`.
`src/` is frozen for this work: no RTL change.

## What "any protocol" can honestly mean

Three layers, each proved once except the last:

1. **Transfer (∀ program, ∀ pin property).** From `ChipCut.trace_refines'`: for any SPI-loaded image and
   any input trace that meets the pin premises, the extracted RTL drives the same pins as the Lean
   machine spec, cycle by cycle. So any property of the machine's pin trace holds for the chip.
   Gap to close: the premises are stated on *cut* (RTL) states; restate them on machine states so
   they can be checked without the RTL model, and give a bounded-horizon version.
2. **Sound checker (∀ protocol spec).** A `ProtocolSpec` = finite parameter space (bytes, phases,
   rates...), a pin stimulus per parameter (reset, SPI image load, peer waveform), a horizon, and a
   decidable expected-output predicate. One theorem `protocol_sound`: if `spec.check = true` then for
   every parameter the *chip* pins satisfy the predicate. Soundness is by construction (the checker
   runs the machine spec itself), so the per-protocol obligation is a single computation.
3. **Instances.** UART TX 8N1 (`code/host2/examples/uart_tx.mas`, all 256 bytes, real 115200 baud
   image) first; then SPI target, I2C, the resident UART learner, CRC reply, as time allows.

Not claimed: a verified Score compiler (the image is the trusted-by-check artefact, compiled by the
Python toolchain and imported as data with its hash), unbounded horizons / unbounded input lengths
(stretch: one symbolic invariant proof for UART TX over byte streams), analog/silicon behaviour.

Trust added: `native_decide` (`Lean.ofReduceBool`, the compiler) for the instance checks, recorded
alongside the existing bv_decide trust. `ChipCut.Tables` stays a hypothesis unless proved in-kernel.
Initial SRAM contents: `InitialConditions` leaves pmem/dmem arbitrary; the check runs from one
concrete content, so the instance theorem either proves content-independence after the load or
states the fixed-content limitation explicitly.

## Interface contract (owner B provides, owner C consumes)

```lean
namespace Metronome.E2E
/-- Pin premises stated on the machine state only (decidable). -/
def MachPinPremises (m : Machine.State) (pin : Machine.PinIn) : Prop
def machPinPremisesB (m : Machine.State) (pin : Machine.PinIn) : Bool
theorem machPinPremisesB_sound : machPinPremisesB m pin = true → MachPinPremises m pin
/-- Bounded whole-chip refinement with machine-side premises. -/
theorem chip_pins_upto (pins : Nat → Machine.PinIn) (cont : ChipCut.Contents)
    (tables : ChipCut.Tables) (initial : ChipCut.InitialConditions cont) (N : Nat)
    (env : ∀ n < N, MachPinPremises
      (ChipCut.machineStateAt pins (ChipCut.absChip (ChipCut.resetState cont)) n) (pins n)) :
    ∀ n ≤ N, <cut pin outputs at n> = Machine.pinsOut
      (ChipCut.machineStateAt pins (ChipCut.absChip (ChipCut.resetState cont)) n)
```
B may strengthen hypotheses only if a field is genuinely needed; any change is recorded here.

## Work split

| Owner | Work | Owned paths |
|---|---|---|
| A | Workspace cleanup after the move to `lean/`: notes into `lean/notes/`, path checks, full check suite rerun, evidence | `lean/*.md` (not `.lean`), `lean/notes/`, `lean/*.py` path fixes, `code/tests/machine_lockstep/` path fixes, `data/raw/lean_cleanup_20261126/` |
| B | Machine-side premises + bounded refinement (`chip_pins_upto`) | `lean/Metronome/E2E/Lift.lean`, `data/raw/lean_e2e_lift_20261126/` |
| C | SPI loader waveform, image import, `ProtocolSpec` + `protocol_sound`, UART TX instance | `lean/Metronome/E2E/{Load,Protocol,UartTx}.lean`, `lean/Metronome/E2E/Images/`, `lean/e2e/`, `data/raw/lean_e2e_uart_20261126/` |
| Orchestrator | `Metronome.lean` imports, README section, STATUS, this file, final composition | shared files |

## Status log
- 2026-11-26: plan written; delegates A, B, C launched.
- 2026-11-26: **Build defect found (orchestrator).** A clean `lake build` of `1b9257d` fails with an import cycle:
  `Metronome.lean` imports `ChipCut.Assembly`, while `ChipCut/State.lean` and `ChipCut/Discharge/BankWire.lean`
  `import Metronome` (root). The working copy only looked built because `.lake/.../Metronome.olean` predated the
  Assembly import (Nov 22 05:59), so the 2026-11-22 "plain `lake build` checks the capstone" claim was not reproducible
  from a clean checkout. Fix: those two files now import the 33 root modules explicitly (root minus Assembly); no proof
  text changed. Fresh timed build in scratchpad `leanprof/` to confirm.
- 2026-11-26: user added "make the Lean more efficient". Findings so far: `verify.py --mutations` took ~133 min in
  the canonical run (147 Yosys+Lean cases, strictly sequential, `lean -j1` each; machine has 12 threads, 15.8 GB RAM).
  Plan: parallel cut groups (`--jobs`, memory-bounded, deterministic output order) after owner A's path fixes land;
  narrower imports for build parallelism; per-module build profile from the fresh build.
- 2026-11-26: **B done** (`Lift.lean`, `lake build Metronome.E2E.Lift` exit 0; `chip_pins_upto`/`chip_pins_all`; axioms standard 3 + inherited bv_decide certs; deviations: structure form, successor ChipRel obtained internally, stream-1 NV kept machine-side, Tables still hypothesis). Evidence `data/raw/lean_e2e_lift_20261126/`.
- 2026-11-26: **A done**: 29 notes `git mv`'d to `lean/notes/` (+ index), `lean_proc.py` path fixed, all checks pass incl. `verify.py --mutations` 20 baselines / 129 mutants rejected in 9,119 s sequential (`data/raw/lean_cleanup_20261126/`). Unfixed: 22 `.lean` docstrings cite notes by bare filename; dangling DEBUG_NOTES/THREAD_NOTES/STROBES_NOTES refs (pre-existing). Orchestrator fixes these after C finishes (touching .lean triggers rebuilds).
- 2026-11-26: verify.py `--jobs N` added (142 tasks: 19 top cases, bank group, 16 cut baselines, 106 per-mutant tasks via a one-case filter on each cut's own mutation table; output in sequential order; failures collected). Time split of the sequential run: core 37 min, units 21, glue 15, top cases 14, hostmap 13, hostread 10. First `--jobs 4` run: `data/raw/lean_verify_parallel_20261126/`.
- 2026-11-26: **C done** (`Load/Protocol/UartTx/UartTxCheck.lean`, `lean/e2e/`; evidence `data/raw/lean_e2e_uart_20261126/`). Generic `protocol_sound_machine` kernel-checked; Lean `spiLoad` = toolchain loader cycle by cycle (14,908 cycles); exact 8N1 beat pattern 521x5,520; Python model 256/256; planted faults rejected. Lean discharged only for a 4-byte sample with the real premise checker (`check_sample`, 1,865 s under contention); all-256 slices `UartTxCheckB0..B3` written, not built (and they use a trivial premise checker). Initial contents fixed to `Contents.init` (independence not proved). Cost ~1 ms/cycle under native_decide vs ~0.07 ms/cycle Python model.
- 2026-11-26: efficiency follow-ups: (i) delegate D (`E2E/Fast.lean`, `UartTxFast*.lean`): next-state premise checker (no double `Machine.step`) + shared-prefix factoring (load computed once), all 256 bytes with the real checker; (ii) orchestrator experiment in scratchpad `leanprof/`: `precompileModules = true` (hypothesis: native_decide runs the machine through the IR interpreter).
- 2026-11-27: **precompile experiment result** (scratchpad `leanprof/`, `precompileModules = true` on the `Metronome` lib): `Metronome.E2E.UartTxCheck` (4 bytes, real premise checker, full 22,717-cycle stimulus each) built in **51 s** vs 1,865 s in the shared workspace (contended; C estimated ~150 s/byte uncontended) — roughly 10-30x, confirming native_decide was running the machine through the IR interpreter. One-time cost: the config change rebuilt everything + C/dynlib per module (3,959 s wall under contention). Plan: switch the real workspace once D and the parallel verify run finish (one rebuild), then run the all-256 check.
- 2026-11-27 ~00:45: **D generic part done** (`E2E/Fast.lean`: `machPinPremisesB2` (rfl), `pass2`, `machineStateAt_congr/_add`, `checkFactored`, `protocol_sound_factored` with the plain conclusion; builds 16 s, kernel-only). Instance `UartTxFast.lean`, slices `UartTxFastB0..B3`, `UartTxFastAll.lean`. Measured under load: 9.08 -> 3.45 ms/cycle (real checker now costs the same as a trivial one) and 5,815,552 -> 2,047,672 cycles for all 256 bytes. Orchestrator stopped D's non-precompiled slice chain (projected ~2 h); slices rebuild after the switch to `precompileModules` once the parallel verify run ends.
- 2026-11-27: **parallel verify** `verify.py --mutations --jobs 4` (`data/raw/lean_verify_parallel_20261126b/`): EXIT 0, 18 baselines accepted, 129 mutants rejected, 0 accepted, 0 FAILED; 5,928 s wall vs 9,119 s sequential (under contention from D's slice builds and the precompile experiment for most of the run). First attempt `..._20261126` INTERRUPTED by the T3 restart.
- 2026-11-27: `lean/lakefile.toml` `precompileModules = true` (real workspace); full rebuild then `build_all_fast.ps1` (slices B0..B3 + `UartTxFastAll`).
- 2026-11-27: all-256 discharged with precompiled modules (45 s); integration suite EXIT 0 (`data/raw/lean_e2e_integrate_20261127/`). DeepSeek review (`data/raw/lean_e2e_review_20261127/review.md`): supported with fixes, no soundness blocker. Fixes applied by orchestrator: stop-bit segment + horizon 10 beats (23,238), `opaque` -> `@[noinline] def` for the UART stimulus/lengths/horizon (orchestrator finding: opaque made the statement's waveform logically unspecified), generic `E2E/Chip.lean` `protocol_chip` with `uart_tx_chip_all` as an instance, Python mirror updated, README/docstrings/evidence notes corrected. Recheck in `data/raw/lean_e2e_fixes_20261127/`.
- 2026-11-27: `@[noinline] def` attempt failed (kernel/elaborator unfolded the 14,776-entry prefix: max recursion, `data/raw/lean_e2e_fixes_20261127/`). Final design: constants stay `opaque`; `E2E/UartTxSpec.lean` pins each with a `native_decide` equation (`preludeArr = preludeList.toArray`, `horizon = 23238`, ...) and restates **`UartTx.uart_tx_chip`** with transparent `stimT`/`okLT` (`okAt 14916 2600`) and numerals; root imports `UartTxSpec`. Final suite `data/raw/lean_e2e_fixes_20261127b/` all EXIT 0 (lake build 279 jobs; 4-byte cross-check; planted faults fast + direct incl. INC/MOD; gen_tables; check_trace; gen_image; check_load; smoke; lockstep smoke). Python mirror with stop bit 256/256 (`..._20261127/model_check_all256.log`). Axioms: `uart_tx_chip` std 3 + 10 native_decide + 96 bv_decide; `protocol_chip` std 3 + 96 bv_decide; `protocol_sound_factored` std 3. **Status: done, uncommitted, awaiting user commit approval.**

## Phase 2: the scenario framework (2026-11-27, user: "could we make a framework to generalise it?")

Goal: a new protocol is **data only** — no per-protocol lemmas, no `opaque`, one `native_decide`.

* `E2E/Scenario.lean` (orchestrator, done, kernel-only): `Scenario α = {params, pre : List PinIn, body : α → List PinIn,
  idle, N, okL}`; `stim a n = (pre ++ body a).getD n idle`; list-driven `passL` + `Scenario.check` (prefix once, each
  tail from its end state, real `machPinPremisesB2`); `check_factored` reduces it to `checkFactored`;
  **`Scenario.chip tables (h : sc.check startState machPinPremisesB2 = true) : ∀ a ∈ sc.params, sc.okL a (sc.chipTrace a) = true`**
  (`chip_of` for any legitimate power-on contents); `check_append` for parameter slicing.
* `E2E/Kit.lean` (orchestrator, done): `Stim.{boot, writeHead, writeData, write, idle, withUio, uio, ui}`,
  `Expect.{out, uioOut, uioOe, segs, firstChange, rotations, asyncFrame, uartLevels, sampleAt, bitsMsb, bitsLsb}`.
* `E2E/Protocols/UartTx.lean` (orchestrator, done): UART as a 6-line scenario, `uart_tx` proved by
  `scenario.chip tables (by native_decide)` in 125 s (all 256 bytes, one module). Axioms: std 3 + 1 native_decide +
  inherited bv_decide. `lean/e2e/FrameworkCheck.lean` (`--run`): sample true; wrong byte / wrong baud / wrong address
  all false.
* `lean/e2e/gen_image.py` generalised: `PROGRAMS` registry (UartTx, SpiTarget, EthTx), `--check` over all; UartTx
  image unchanged.
* Instances (delegates, DeepSeek V4.1 Flash high): **S** `Protocols/SpiTarget.lean` (spi_target.mas, a peer-clocked
  protocol, parameter = controller clock and/or MOSI data), **E** `Protocols/EthTx.lean` (eth_tx.mas, Manchester
  10 Mbit/s). Framework files are orchestrator-owned; delegates put helpers in their own file and report proposals.
- 2026-11-27: **S done** (`Protocols/SpiTarget.lean`, 28 params: SCK half 8..20 + MOSI variants; MISO at every fall + host readback of RX buffer = MOSI; faults rejected; h=4 still works, reported). **E done** (`Protocols/EthTx.lean`, 256 last-byte payloads, cycle-exact Manchester + OE; stimulus = image writes reordered, rewind after data write). Root imports all three; `lake build` 300 jobs exit 0; axioms std 3 + 1 native_decide + 96 bv_decide each, `Scenario.chip` none native. Evidence `data/raw/lean_e2e_framework_20261127/`. Proposals not yet applied: `Stim.hostRead`, `Expect.packBits`, a Manchester predicate, a diagnostic `checkParts`. Status: done, uncommitted.

## Phase 3: closed loop + building blocks (2026-11-27, user: "focus on doing these shared building blocks - make it able to prove _any_ protocol (as general as possible)")

* `E2E/Reactive.lean` (orchestrator, done, kernel-only): `Peer σ` (sees this cycle's outputs, drives this cycle's inputs), `Loop α σ` (open-loop prefix + peer per param), `loopRun`, `Loop.check`, `Loop.cutSys`/`cutTrace` (cut coupled with peer), **`Loop.chip`/`chip_of`** (std 3 + 96 bv_decide), `check_append`. `Scenario` = special case (`Peer.replay`).
* `Kit.lean` additions: Stim.{hostRead, clocked, uartBits}; Expect.{packMsb, packLsb, hostRead, wave, manchester, edges, sampleOnEdges, openDrain}; Peer.{replay, comb, openDrain}; Scenario/Loop.diagnose. SpiTarget/EthTx refactored onto them (rebuilt, same theorems).
* `e2e/LoopCheck.lean`: replay loop true / wrong byte false / reset-on-start peer false ×3; start bit at 15924. Evidence `data/raw/lean_e2e_framework2_20261127/`.
* Delegates launched: **I** `Protocols/I2c.lean` (I2C controller vs reactive ACKing target, Loop); **R** `Protocols/UartRx.lean` (receiver, byte × baud error sweep, host readback).
- 2026-11-27 evening: delegates I/R interrupted by a thread stop, resumed from partial files. **R done** (`Protocols/UartRx.lean`, new `uart_rx.mas`, 427 params, ±5% proved inside measured −5.6..+5.4%, 4 slices). **I done** (`Protocols/I2c.lean`, `i2c_controller.mas` from scorec output, Loop with registered ACKing target, 256 bytes + `i2c_nack`). Orchestrator: `Peer.replay` tape-based, `Peer.busLine`/`openDrainReg`; UartRx import; full build 315 jobs exit 0; axioms all clean. Generic `System` layer handed to ASIClib thread at user request. Evidence `data/raw/lean_e2e_framework3_20261127/`. Status: done, uncommitted.
