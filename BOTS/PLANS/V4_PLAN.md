# Metronome v4 plan: layout headroom and on-chip transcription ("listen, then speak")

**Status.** Centralized A1/A2 v4 passed the 60 MHz routed timing, electrical and Tiny Tapeout precheck gates. The resident UART image passed full-chip RTL and four routed gate scenarios. The 45% split and the 3 ns timing repair variant failed slow-corner timing. All 214 selected routed regression cases passed after the Score fixture recovery. The pod is EXITED. Baseline: branch `metronome-v3.0` (HEAD e8f669f plus the v3 working tree). All area figures below are **estimated** unless they cite a synthesized or flow-measured source. The section 7 instruction estimate is historical and superseded by section 7.2.

## 1. Question and short answer

Competition brief and FAQ re-read 2026-11-17: [official rules](https://blog.janestreet.com/protocol-emulator-asic-competition/). They retain 8x4 CMOS5L/main-template, 24 digital I/O, 60 MHz confirmed OK, January 18 2027 deadline, and flexibility as the main judging criterion.

User ask: a much tighter layout and routing, so the transcription idea and an inference engine fit entirely on chip. Is that possible with current Metronome, and how could it evolve?

**Short answer.**
- **Not as a dedicated inference block on the current floorplan.** v3 synthesizes to 292.0k µm² against a routable limit of about 300k (`sim/numerics/v3_area/AREA_V3.md`, synthesized). The die is fixed at 8x4 tiles (1724 x 710 µm, from the v3 GDS). A humphrey-style hardware inference tile (histogram RAM, parallel CRC engines, arithmetic) would be roughly 40-80k µm² (estimated). No controlled layout experiment has yet demonstrated that much additional capacity. A dedicated inference engine is not explicitly forbidden by the rules; its value would depend on how it supports the programmable emulator. The preference for reusable arithmetic and existing protocol engines is our architectural judgment, not a stated judging penalty.
- **Yes, as firmware on the machine Metronome already is, with one small architectural change.** Most of the inference pipeline maps onto units that exist today:

| Host step (`code/host2/transcribe/`) | On-chip mapping | Exists in v3? |
|---|---|---|
| Record the wire | S0 edge capture: 32-bit records `{DC[18:0], PIN[12:0]}`, 1-cycle resolution, up to 512 records (SPEC_V2 12.4) | Yes |
| Idle level, start polarity | Read the first record | Yes |
| Bit time from run lengths | Integer search over captured deltas (min-cluster, then a refined sum/count); multi-precision on the 8-bit accumulator with carry | Yes, slowly; a small arithmetic helper is optional |
| Framing: data bits, parity, stop bits | **Hypothesis test by replay:** configure a real receive line with a candidate framing, replay the capture into it, and count framing errors. The chip's own decoders are the oracle | Needs config written by the cores, plus internal loopback |
| Manchester vs NRZ | Run-length ratio test in firmware | Yes |
| CRC catalogue search | Write each catalogue polynomial into an LFSR unit, run the captured frame through it, and compare | Needs core-writable `POLY` |
| Emit a score | Stays on the host as formatting only: the chip exposes the **learned configuration**; the host turns it into a `.score` (a decompiler). Replay needs no host decision | Host |

The single enabling change is **core-writable configuration**: configuration is host-written and program-invisible today (SPEC_V2 section 1). The latch bank already has a write path; v4 adds a second requester from the move bus. Everything else is firmware, plus loopback.

**The story this gives (judging fit):** "Metronome learns a protocol it was not designed for, by searching over its own configurations with its own receivers as the test." That is a flexibility and novelty argument, not a fixed-function block. It also turns the V3_RIVAL_IDEAS line "humphrey does inference in silicon; we do it on the host" into "we do it on chip, without a dedicated block".

## 2. Where the area is (v3, synthesized, typical library, pre-route)

| Block | µm² | Share |
|---|---|---|
| `md2_cfg_bank` (2,112 latch bits) | 69.2k | 24% |
| top level (MISR, DBG, pin muxes, glue) | 60.0k | 21% |
| `md2_line` x 4 | 59.0k | 20% |
| cores x 2 | 43.1k | 15% |
| streams x 2, mem | 23.8k | 8% |
| acc, host, LFSRs, counters, shifters, threads, SRAM wrappers | 37.0k | 13% |
| **Total** | **292.0k** | |

Physical facts that bound the layout: three SRAM macros take about 21.7% of the die (V2_DESIGN 4.4, calculated); routing over a macro is blocked on Metal2-Metal4 (ARCHITECTURE, literature); v1 synthesized 287.8k and routed at 356k (repair buffers); `PL_TARGET_DENSITY_PCT` is 45 (`src/config.json`). The limit has been **routing congestion, not placement area** since D14 (35% of g-cells overflowed at 418k).

## 3. v4 additions, minimum first

| # | Addition | Est. µm² | Needed for |
|---|---|---|---|
| A1 | **Core-writable configuration:** move destinations `CFG.A` (address) and `CFG.D` (data) into the latch-bank write port; host has priority; the existing write-spacing rule (the 2-cycle latch SDC exception) is kept by a one-write-per-2-cycles interlock | 2-4k | everything |
| A2 | **Internal loopback:** a pin-table input selector that feeds a line's input from a stream bit instead of a pad (playback of S0 records via S1, or a dedicated replay mode of S0) | 1-3k | framing search |
| A3 | Optional **wide compare/accumulate helper** (24-bit add/compare on `DC` deltas) | 5-8k | firmware size and speed; stage 1's measured carry chains make program capacity a concern (7.1) |
| A4 | Optional core-writable program memory (self-load of the replay template) | 1-2k + arbitration risk | host-free replay |

**Minimum viable v4 = A1 + A2, about 3-7k (estimated).** That alone may not fit at 97% once repair buffers are added (v2 needed +24.3k of repair on the 135k skeleton, V2_DESIGN 4.8), so the layout work in section 4 buys margin for it rather than enabling it from nothing.

**Program memory is the real budget, not logic.** Each core has 256 x 64 words. Plan: core 0 holds the inference program, core 1 holds a parameterised replay template (UART-class TX). If inference does not fit in 256 words, the host loads the inference program, the chip runs it, and the host then loads the replay template. The host still never sees the waveform; it only moves images. That is an honest, stated limit, and A4 removes it if area allows.

**Capture budget (calculated from SPEC_V2 12.4):** 512 records maximum, minus the RAM used by inference state. A UART byte gives at most 10 edges, so a 2 KB capture holds roughly 40 or more bytes, more than the host tool's minimum of 4 frames. CRC search needs at least 2 frames with a CRC, so it suits short frames.

**Scope.** On chip: NRZ/UART-class framing, rate, parity, stop bits, Manchester classification and catalogue CRC. Not on chip: general grammars, bit stuffing, multi-wire protocols. Those stay host transcription, and the write-up says so.

## 4. Tighter layout and routing: levers, ranked

Each lever is measured by a flow run before it is relied on. "Gain" is routed-area-equivalent headroom, estimated.

1. **Distribute the configuration latches (RTL-level, likely largest gain).** The central 2,112-bit bank fans out to every unit; that global wiring is a likely congestion source (hypothesis, not yet measured: check the v3 congestion map for hotspots between the bank and the lines). Instantiate each unit's latches inside the unit and keep one shared write bus (address and data broadcast), so long wires carry 8 data bits plus address instead of hundreds of configuration bits. Gain: unknown until measured; this is the first experiment. Risk: the latch timing exception must follow each latch, and the GL write-path check (D24) must be redone.
2. **Floorplan the macros for routing, not just fit.** Put all three SRAMs on die edges with pin edges facing the core, remove narrow channels (the v1 r5 short came from a 45 µm channel), and test one `512x64` program memory shared by both cores against two `256x64` (fewer macro edges, but one port: needs a fetch-arbitration study and probably fails the Ethernet budget of ARCHITECTURE 6.5, so it is an experiment, not a plan).
3. **Regular placement of the four lines** (placement regions or guides, one per line, next to its pins). This shortens line-to-pin-table wiring. Gain: modest. Risk: low.
4. **Density and congestion tuning:** sweep `PL_TARGET_DENSITY_PCT` 45-65 with `GRT_ADJUSTMENT` and layer adjustments. This only helps once 1-3 have reduced congestion; alone it repeats D14.
5. **Logic diet (fallback, reduces flexibility).** For example 4 to 3 lines saves about 15k plus its configuration bits (estimated). Only with an explicit user decision, because it changes the competition capability.

**Controlled follow-up after the initial probes.** Compare one unmodified v3 baseline and one real layout-lever variant with the same input/tool/PDK/clock and matched flow knobs. Moving latches between RTL module boundaries alone does not guarantee physical locality: check the synthesized connectivity and actual placement. Preserve the address/data staging, reset release, byte clock gates and write-to-visibility latency; avoid replicating a full bank front end per unit without accounting for its area. Any renamed or distributed latch must still be covered by the exact SDC exception, and write-path RTL/GL checks must precede a fit claim. Use native GRT overflow and timing reports to test the congestion hypothesis; `def_hotspots.py` wire-length bins are a geometry proxy. A positive result must pass the complete flow and TT precheck, not just the collector's nominal-corner `pass` field. A failed synthetic probe is neither a universal capacity bound nor evidence that a differently connected feature cannot fit.

**Next experiment: distribute the line configuration latches.** Start from the frozen v3 input `data/raw/v4_phase1_20261117/v3_baseline/tt_project.tgz` (SHA-256 `6ce95299498ac0e7875dd49e006f20088772cf26834c06152cc039ef3d0d15ab`). The existing `src/project.v` line instances each consume one 32-byte slice of `cfg`, with live bits selected by `CFG_MASK`. The frozen mask contains 225 live bits in 29 implemented bytes per line. Splitting all four slices moves 900 latches into line-local banks and leaves 1,212 in the central bank. Routed placement will show their physical locality. These are calculated counts from the frozen mask.

- Use one reset synchronizer and one staged address/data/write-enable path. Decode the staged address in local byte gates, preserve masked zeros, and retain the existing `u_l` latch cell naming scheme. The write must remain visible at the same cycle with the same address map and spacing requirement. Preserve and check the D24 setup-2 and hold-1 constraint on all 2,112 mapped latch D pins.
- Verify host writes at line boundaries, reset and the earliest legal successive writes before physical runs. Compare hold behavior and line output visibility against v3 in RTL and the gate-level write-path checks. Inspect synthesized connectivity and routed placement to establish whether the latches moved near their consumers.
- Compare unballasted control and unballasted split variant at the same 55% placement density with the same macro locations, IHP PDK, 16.667 ns clock and repair settings. Use the routed standard-cell area, repair buffer area, configuration-net span, native congestion and three-corner setup/hold plus electrical and TT prechecks. Add the same ballast to both only if needed to measure the capacity difference at that load.

**Matched 55% comparison (2026-11-17).** Checked inputs: `data/raw/v4_split_checked_20261117/control.tgz` (SHA-256 `3282bf5dca6e49586394cbae15b944c27a56089239ecc40e975b5884c6c2997f`) and `split.tgz` (SHA-256 `f3d0a5105061f678c77260e381eb7b9efa943921fe71f51087b4727ce4d444a1`). The difference is confined to `src/project.v` and `src/md2_cfg_bank.v`, with the same 55% setting. Split-only differential RTL and flattened Yosys checks pass. Both hardens stopped before detailed routing. The split saved 4.35% direct configuration-net HPWL at first global routing. The large repair buffer increase blocked final qualification. The matched 45% follow-up uses only a density change. See [physical evidence](../../data/processed/v4/phase1/report.md).

**Target:** free at least 25k µm² routed-equivalent headroom at all three corners with full TT precheck, LVS and STA clean, before A1-A2 go in. Kill criterion: if levers 1-4 free less than 10k, ship the minimum (A1 + A2) only if a flow run closes with it; otherwise keep on-chip inference as a model-level result and document it.

## 5. Phases and gates

**Phase 0: firmware feasibility on the model (local, no compute cost).**
- Add A1 and A2 to the cycle model (`code/md2/`, `sim/reference/metronome2/`) behind off-by-default enables, with the v3 discipline: at reset the machine is cycle-identical to v3.
- Write an **integer reference** of the inference (Python, fixed point, no floats), and check it against `transcribe.infer` on the existing `code/tests/transcribe` corpus (53 tests).
- Write the inference program for the assembler and run it on the model against the same corpus.
- **Gate:** model-level agreement with the host tool on every UART case, and instruction count reported against 256 words. Decides between the single-image and two-image plans.

**Phase 1: layout headroom study (RunPod; authorized 2026-11-17 within USD 30 combined compute cap).**
- Experiments: lever 1 (distributed latches) first, then 2-4 on the v3 tree with no new features, so the gain is measured alone.
- **Gate:** at least 25k freed with clean signoff (section 4 target). Record each run as in the v3 campaign (raw to `data/raw/`, report to `data/processed/v4/`).
- **Actual initial campaign:** synthetic ballast probes, density and macro-position variants on frozen v3. These characterize sensitivity to added logic; they do not implement lever 1 or establish area freed. The original-density unballasted baseline passed. The controlled layout variant and its matched-density control remain to be run for that gate. Final probe results belong in `data/processed/v4/phase1/report.md`; preserve failed runs.

**Phase 2: RTL.** A1 and A2 (A3/A4 if Phase 1 allows) in `src/`, blocks testbench, RTL lockstep against the extended model, and formal k-induction on the host/core configuration-write arbitration (priority, spacing interlock, no lost or doubled writes) with planted mutants, as for `v3_freeze`.

**Phase 3: physical closure and the full campaign** (the v3 matrix: TT precheck, DRC, LVS, three-corner STA, GL, SDF, Score, protocols).

**Phase 4: demo and write-up.** "Listen, then speak": an unknown UART-class transmitter (random rate, framing, parity, optional CRC) is captured; the chip infers it and configures itself; it replays a frame that the independent reference codec decodes identically. The host only starts the run and reads back the learned configuration. Evidence class stays model/RTL/GL until hardware exists.

## 6. Decisions needed and risks

**Authorization and unresolved scope choices:**
- Phase 1 compute is authorized: user raised the combined compute cap to USD 30 on 2026-11-17 (prior recorded estimate USD 19.581767; storage excluded). No repeat authorization is needed within that scope and cap.
- Whether a logic diet (lever 5) is acceptable if the layout levers fall short.
- Whether the two-image plan (host loads inference, then replay) counts as "entirely on chip" for this goal, or whether A4 is a requirement.

**Proceeding without the user (reversible defaults):**
- Branch `metronome-v4.0` from `metronome-v3.0` when work starts.
- Phase 0 first, because it is free and decides how much area actually matters.
- UART-class scope on chip.

**Risks:**
- Core-written configuration reopens the latch write-timing exception: a core write landing during use gives mixed values (SPEC_V2 9a.11). The firmware must follow the same contract the host loader enforces. The model flags violations (`contract_violations`) and the formal check covers the arbiter.
- The 97% starting point: every gain must be measured, and no feature lands on an estimate.
- Replay-based framing search needs the line to accept input from a stream at bit rate. The A2 design must be checked against the tap and snapshot timing of SPEC_V2 3.4-3.5.
- The hardware evidence gap (V3_RIVAL_IDEAS 5) is unchanged; the FPGA port would show the listen-then-speak demo on real parts and is worth more than either feature alone.

## 7. Phase 0 results (2026-11-17, model level only)

Branch `metronome-v4.0`, baseline snapshot `refs/v4-baseline/20261117` (994d264, the v3 working tree). Decision D47. Normative text: SPEC_V2 section 13 (model only; `src/` is untouched).

**A1 and A2 in the cycle model.**
- **A1, `CW.AL`/`CW.AH`/`CW.D`.** One bank write port. The latch spacing rule is enforced by holding a host write for one cycle, the host has priority, and a lost write sets sticky `CWOVR`. Cores reach the configuration blocks plus DBG `ECTL`/`EMASK`/`RLV`.
- **A2, `ECTL.RPL` + `RLV`.** S0 replays capture records into the pins, using a two-deep record buffer with `DC` as the timer.
- **Tests:** `code/tests/md2/test_v4_model.py` passes 23/23:
  - timing (t+3 visibility);
  - rate and overrun;
  - runtime targets;
  - the contract;
  - a random spacing property over 8 seeds with host SPI writes;
  - replay mirrors capture cycle for cycle over 6 seeds;
  - starve on 1-cycle intervals;
  - replayed edges drive triggers;
  - 3 mutants rejected.
- The existing model suites still pass, so the machine is cycle-identical when the v4 features are unused.

**On-chip specialisation: autobaud plan A** (`code/scorec/scorec/autobaud_a.py`, `autobaud={"plan": "A"}`).
- **Normal form.** The receiver is compiled so that only MOD and the 50 % tap depend on the rate.
- **Firmware.**
  - It sums 8 sync-bit capture records with 8-bit carry chains.
  - It shifts with LFSR 1 at polynomial 0, which acts as a free 32-bit right shifter.
  - It checks for a break of at least 12 bit times.
  - It writes 4 bytes by CW, arms the line and stops.
- **Size:** 91 instructions on core 1 plus 7 init moves on core 0. The burst rule is kept.
- **Evidence, model + reference codec** (`code/tests/scorec/test_autobaud_a.py`, record `data/processed/v4_autobaud/`):
  - No host action after the load.
  - Bit time within 0.2 % (measured 32-608 ppm).
  - Pass window −80 % to +180 % master error at 115200; +200 % fails on latency.
  - No error flags or contract violations.
  - A missing break or a 10-bit break is rejected and the capture restarts.
- **Limit (measured):** the firmware takes 354-371 cycles from the last sync edge to arming. With data straight after the header that bounds the rate at roughly 320 kbaud; above it LIN's response space is needed. At 460800 baud back to back, the first data byte is lost, and a test documents this.

**Integer reference of UART inference** (`code/host2/transcribe/chipinfer.py`, `code/tests/transcribe/test_chipinfer.py`).
- It works from capture records, with fixed-point bit time `T16`, the firmware's restoring division and declared widths.
- The learned beat is `INC = sum k`, `MOD = sum r`, so the beat generator does the final division.
- It matches the host tool on all 36 corpus cases (12 framings x {exact, ±1.5 % with ±2-sample jitter}): same framing, idle, stop bits and words, with the learned rate within 0.5 %. 38 tests pass.

**Historical instruction budget for full on-chip inference (estimated; superseded by 7.1).** Built from the measured cost of the autobaud primitives: a 24-bit accumulate from RAM is 21 instructions, a 16-bit add 6, a 3-level compare 7, a 16-bit CW write 2-4.

| Part | Est. instructions |
|---|---|
| capture set-up and wait | 10 |
| shortest run over the records (24-bit compare and copy) | 25 |
| cluster sum and count | 25 |
| restoring division routine (32/24) | 40 |
| tolerance tables by repeated addition (`(j ± 0.34) T`) | 30 |
| quantise loop over the runs (table scan, no division) | 40 |
| refinement sums and control (3 candidates x 3 passes) | 35 |
| frame decoder over (level, k) runs per hypothesis | 50 |
| hypothesis loop and selection | 30 |
| stop bits | 20 |
| learned beat (MOD/INC) and apply/report by CW | 40 |
| **Total** | **about 345 (range 300-420)** |

That is more than one core's 256 words and fits two cores only if the receiver and replay programs stay small. Options:
1. **Two-image plan.** The host loads inference, then the replay template; the host never sees the waveform.
2. **Split across both cores.** Inference runs before any protocol program is needed.
3. **A3 wide helper.** A 24-bit add/compare/shift unit, about 5-8k µm², estimated to cut the total to roughly 150-200.

**Phase 0 next steps (updated after stage 1):**
- Stage 1 is implemented and measured in 7.1.
- The framing decoder and replay self-check remain unimplemented (apply the learned configuration to a real receiver line and replay the capture through it, expecting zero framing errors).
- Decide among options 1-3 using the measured remaining firmware count and physical evidence. No fit claim follows from estimates alone.

### 7.1 Stage 1 firmware, measured (2026-11-17)

`code/host2/transcribe/fw_stage1.py` implements the bit time of an unknown NRZ wire as firmware, with no host action after the load. It captures 64 edges itself, applies the learned beat (INC 32, MOD TU) to line 0 by CW, and writes a result block.

Algorithm: `chipinfer.stage1`, with values in 1/32 cycle straight from the capture bytes.
- Shortest run, then a cluster mean.
- Candidates TU0/1, /2, /3.
- Three refinement passes of round-and-tolerance quantisation.
- 90 % used-run acceptance.

Machine techniques:
- **Subroutines as server threads on core 1.** A 32/16 division and a per-run quantiser run as threads; the caller sets a flag and polls.
- **Carry kept in F1.** Multi-byte arithmetic costs 4 instructions a byte.
- **LFSRs at polynomial 0** serve as 32-bit storage and right shifters.
- **The burst rule is kept** and passes the static check.

**Measured size: 231 instructions on core 0 + 103 on core 1 = 334.** Everything on one core needed 290 words and did not fit 256. So stage 1 alone already costs about the whole earlier estimate (345) for full inference; the estimate was too low.

**Run time:** about 82k cycles from load to done for 115200 8N1, including the capture (calculated: the compute part is about 30k cycles, 0.5 ms).

**Evidence** (`code/tests/transcribe/test_fw_stage1.py`, 26 pass; record `data/processed/v4_phase0/fw_stage1.json`):
- Bit-exact with the integer reference on the words the chip captured, for all 24 corpus cases (12 framings x {exact, +1.5 % with ±2-sample jitter}).
- Learned rate within 0.5 % of the true rate.
- 9600 baud reports "bit time too long" (limit: bit < 2048 cycles, >= 29.3 kbaud).
- No CONFLICT, MEMHAZ, CWOVR, LATE, OVR or contract violations. Cycle model only.

**Revised budget for full inference:** stage 1 is 334, and stage 2 (frame decoder, hypotheses, stop bits) is estimated at +120-180. The arithmetic is **454-514** instructions, compared with the two cores' 512 words. Stage 1 leaves 25 words on core 0 and 153 on core 1; aggregate capacity alone does not prove a workable allocation. The lower estimate leaves 58 words for receiver/replay code and the upper estimate exceeds capacity. Thus resident full inference plus replay has **not been demonstrated to fit**, rather than proven impossible. A two-image approach removes the need for resident protocol code but still needs a measured inference image that fits.

**Conclusion:** full on-chip inference needs one of the following:
- the two-image plan (inference image, then the protocol image; the host never sees the waveform);
- the A3 wide-arithmetic helper. On this evidence most of stage 1's code is carry chains and 24/32-bit compares, so the estimate falls to about 150-200 total.

**2026-11-17 recovery verification.** Focused stage-1 firmware (26), integer-reference (74) and v4-model (23) tests re-run: **123 passed in 490.37 s** on Python 3.12.10 / pytest 9.2.0. The 82,380-cycle count/result record reproduced exactly. Frozen 71-file input archive, per-file hashes and result: `data/raw/v4_firmware_recheck_20261117T163410Z/`. This strengthens reproducibility of model evidence; v4 RTL/physical integration remains unimplemented.

**Phase 1 closeout, 2026-11-17 19:17 UTC.** All eleven hardens finished. The zero-ballast baseline and `b16d55` passed the extracted timing, electrical, route DRC, LVS and antenna checks and Tiny Tapeout precheck. The loaded probe used a 55% density target and retained +0.294 ns of slow-corner setup slack at 16.667 ns. This provides a viable starting setting for the controlled layout experiment. The amount of capacity gained from latch distribution and the fit of A1/A2/A3 remain unmeasured. Pod 48rkyrtvzlr55o was confirmed EXITED after the user waived archive verification. See [the Phase 1 report](../../data/processed/v4/phase1/report.md) for the live results and evidence retained at shutdown.

## 7.2 Resident UART framing and transmission (2026-11-17)

**Word count:** 243 words on core 0 and 233 on core 1 (476 total), including the transmit path. The 256-word bound on each core and the assembler's static burst check pass. The existing S1 stream and a beat-triggered transmit thread fit in the measured word budget. A3 and A4 are unnecessary for this UART demonstration.

**Method.** A second quantisation pass packs logical bits through S1. Firmware tests 5?9 data bits and none/even/odd parity, selects the first shortest candidate that accepts every complete frame with at least four frames, and records the smallest observed stop interval. It reuses the learned line rate to transmit the validated prefix through the last complete frame on O8. This is a packed-bit replay method. A separate S0 raw-edge replay case validates the internal replay hardware. The terminal report carries the complete-frame count and stop-interval lower bound.

**Limits.** Quantisation accepts interior runs from 1 to 15 bits; the transmitter requires at least 16 clocks per bit. First-edge polarity and LSB-first framing assumptions still apply. A longer idle between complete frames can look like additional stop bits. The firmware chooses one candidate where two framings fit the same sequence. The UART demonstration is one resident image. Manchester classification and catalogue CRC remain host-side.

**Evidence.** `code/tests/transcribe/test_fw_stage1.py` uses independent codec decoding of three clock-error and jitter cases: 8N1, 7E2, and idle-low 8O1. The words match the captured input prefix. An 11-case cycle-model sweep of the supported UART corpus reproduced the expected learned framing and independently decoded the transmitted payload prefixes at +1.5% clock error and ?2 sample jitter. The conditions and results are in `data/raw/v4_feature_checked_20261117/uart_firmware_sweep.json`. Stage 1 plus raw edge replay passed full-chip lockstep via SPI. Stage 2 also passed 202,213 cycles of full-chip RTL lockstep at 24 clocks per bit, including SPI load, pin input, learned-rate O8 transmit and SPI status readback. The local RTL/lockstep/formal suite passed 44 tests. The transcription/model suite passed 181 tests, followed by two focused transmit boundary cases at 8 and 16 clocks per bit. The 45% centralized build with the 6 ns repair target passed physical qualification and all four v4 gate scenarios. Its worst slow setup slack is +1.463 ns and its worst fast hold slack is +0.081 ns. The feature build adds 17,124 ?m? of standard cells at floorplan versus the clean-source 45% v3 control, above the original logic estimate. Local hierarchical synthesis of an alternative shared replay comparison increased mapped cell area by 987 ?m? and the RTL stayed on the original comparator.


## 8. Physical selection and remaining layout work (2026-11-18)

Select the 45% centralized build with the 6 ns setup repair target. The archived harden retains two unused split constants removed in the working tree. The alternative split remains reproducible from its frozen inputs. All geometries and terminal checks are in the [physical study](../../data/processed/v4/phase1/report.md).

- The 45% split saved 42,142 ?m? of routed cells and 39,234 ?m? of timing repair buffers, with ?0.613 ns slow setup. Its worst path launches at `frz` and ends at line 0's committed-symbol register. The 3 ns variant likewise launches at `frz` and ends at a pending configuration-write address bit. Start with extracted freeze fanout and placement evidence. Compare a localized physical solution at the same clock while preserving broadcast timing. Test a macro corridor adjustment separately if the placement evidence calls for it.
- The 3 ns setup repair target reduced routed area but missed timing and left eight slew violations. The 6 ns variant closed with the full precheck and gate smoke.
- Further on-chip protocol families require distinct inference evidence. The demonstrated UART mode keeps all four lines and uses the existing two 256-word program memories. The host transcription path retains Manchester and catalogue CRC support.

The full routed gate/SDF/Score/protocol matrix is now audited at **214 passing cases**. The compact regression archive SHA-256 is `c9aeee970b50767a4ff36fc229133a35a76979e8bcccdf56b283a6750e829340` and contains 743 verified members. The initial Score failure from an absent spec fixture is retained. The four rerun modes passed on the same routed design. Pod exit was confirmed at 01:30:53 UTC with combined compute estimated at $25.05, and both schedules are disabled. See the physical report for the exact corner checks, native paths and simulator evidence limits.

## 9. Reproduce the resident UART demonstration

Use the qualified centralized build for the board and release path. The first task is to expose the tested P5-to-O8 resident image through the existing transcription CLI and document the SPI load, repeatable UART stimulus, expected replay, and status readback. The deliverable is the existing image format, so the host can apply its ordered writes with the usual loader. Verify the exported writes against the full-chip scenario's assembly and rerun that scenario. Update the Tiny Tapeout datasheet and evidence index from the current pin map and archived closeout.

The image export, 115200 baud recipe, datasheet refresh and evidence index are complete. The next release task is to capture the demo on FPGA or a compatible board when available, then bind the final source revision to the Tiny Tapeout GDS and precheck evidence. Record the input and replay traces, chip and SPI clock rates, board wiring, and mailbox and RAM readbacks. See [STATUS](STATUS.md) for the fresh tests.

If additional routed area is needed, use the frozen 45% v3 split as the experimental baseline. The archived slow paths run from `frz` to line 0 `committed[0]` in that split and to line 1 `committed[2]` in the selected v4 feature build. The failed v4 3 ns trial ends at `cw_pending_addr[5]`. These path samples establish the endpoints. Inspect the extracted fanout, capacitive load, buffering and placement before changing the flow.

Compare one physical-only localization or buffering change against the frozen split at the same 16.667 ns clock, density, constraints and repair settings. Check same-cycle freeze and step behavior, host/SPI behavior and D24 write spacing with gate-level lockstep. Retain all 2,112 D24 latch-D endpoints in each corner. Require nonnegative setup and hold in every nominal corner, zero electrical, route DRC, antenna and LVS violations, and a passing Tiny Tapeout precheck before counting any area saved as qualified capacity.

## 10. Competitor follow-up (2026-11-18)

These are proposals on the qualified v4 baseline at `b7b4068`. Jane Street's
[judging criteria](https://blog.janestreet.com/protocol-emulator-asic-competition/#faq)
put reprogrammability first. Public rival evidence is reported by its authors.
V4 has room for 256 instructions on each core and 2 KiB of data SRAM. The following
prototypes target the existing hardware and can be evaluated locally.

**Implementation checkpoint.** User authorized the four proposed prototypes.
DeepSeek owns disjoint SPI learning, I2C arbitration, and quad-SPI files.
The main checkout owns UART reply generation, CLI and integration. Keep
RTL and reference-model changes out of scope for the first milestones.
For UART, share capture and framing with the current image, use the learned
width and parity registers to stage fresh bits, and compare the decoded result
with a byte excluded from the training stream. Give each prototype a deployable
normal program image and a test through the independent peer or decoder.

1. **Learn an unknown UART format and send a new message.** The current resident
   image sends the validated training prefix. Use the learned bit period, polarity,
   width and parity to construct a fresh frame from a preloaded challenge byte.
   [Escapement's learner](https://raw.githubusercontent.com/parthDOOM/escapement/master/docs/20-LEARN.md)
   shows the value of holding the output payload out of the recording. Metronome
   can try that demonstration with the inference and encoding in one resident
   program. The existing framing-only image assembles to 243/197 words and passes
   the static burst check, leaving 13/59 words for encoding and transmission.
   This is a measured budget, and firmware fit remains to be demonstrated. First
   milestone: blind 8N1 and 7E2 inputs at two rates, independent decode of the
   held-out byte, legal configuration writes, clean flags, and full-chip lockstep.
2. **Change roles when the wire disagrees.** [RelWire](https://github.com/lblommesteyn/relwire)
   describes a controller becoming an observer after lost arbitration. Start
   with a Metronome I2C controller that detects a mismatch at the SCL-high tap,
   releases both open-drain outputs and follows the winner through STOP. Model
   and then drive a second controller and an independent target at 100 kHz.
   Sweep the loss bit and stretch one clock. Check output-enable after loss
   and decode the winner's transaction independently. An output-enable release
   property would extend the current named-program proof work to a reactive case,
   drawing on [Pinwheel's explicit refinement scope](https://github.com/attilio-castano/pinwheel).
3. **Use multi-lane symbols in Score.** [PRISM](https://github.com/kdp1965/ihp-um-janestreet-prism/blob/main/docs/info.md#17-chromas)
   already documents quad-lane SPI. Metronome has four staged symbol bits and a
   clock segment input to each pin table, while Score's G2 limits independent
   simultaneous data from one owner. Start with one slow quad write/read exchange
   against an independent synthetic memory peer. Stage a nibble with `L.SYM`,
   map it to four bidirectional outputs, and use one `PINS.LO` read in a
   tap-triggered burst while the peer holds the input nibble. Verify all 256 byte
   values, the input sampling window, and output-enable during lane turnaround
   before generalizing the syntax.
4. **Run an independently picked post-freeze challenge.**
   [Wirelingo's blind test](https://raw.githubusercontent.com/josusanmartin/wirelingo/main/docs/blind-test.md)
   adds two device interactions to a frozen chip with independent pin-level peers.
   Publish the Metronome RTL and toolchain hashes and let a reviewer fix the
   device operation and acceptance vectors before implementation. Give the
   implementer the public manual and let them ship a Score or assembly image.
   Preserve a pin trace, the peer's checker and any fit failure. This provides
   independent evidence that the v4 image interface supports new protocols.

Two separate firmware experiments came out of the DeepSeek review:

- **Learn a clocked bus.** Capture SCK, CS and one data lane in the same S0
  records. Start with a documented training byte and a CS-framed transfer near
  1 MHz. Classify clock and select polarity, try the plausible sample edges,
  and use the winning configuration to decode a second transaction through a
  follower line. Report ambiguity when the waveform and training data fail to
  distinguish the edges. Bit order needs an explicit convention or training
  vector. Multi-pin capture is available; this path does not require multi-pin
  replay. Cap capture below the full 512 records to leave room for results.
- **Identify a limited set of check fields.** The
  [archived Humphrey README](../../data/raw/competitor_scan_20261113/readmes/mrnathanhumphrey-droid__protocol-emulator-asic.md)
  describes on-chip CRC parameter recovery. Try a separate image with a known
  frame boundary and two or three predeclared CRC profiles. Its acceptance
  case uses varied training frames, an independently decoded held-out
  frame and an explicit ambiguous-result path. The model's core-write contract
  rejects LFSR polynomial changes with `RUN_global = 1`, so use preconfigured
  LFSRs or software CRC for the prototype. The 153-word margin belongs to
  rate-only inference; the framing-only image leaves 59 words on core 1.

Two supporting checks also follow from the review. Use an independently authored
[Verilog UART](https://github.com/alexforencich/verilog-uart) as a peer for the
8N1 case. Run the same SPI-loaded image on RTL and routed gates and show the
peer's framing-error response to a bad stop bit. Add a calculated receive timing
envelope for the compiled 8N1 reader. Account for synchronizer latency, phase
rounding, sample tap and rearm delay, then compare the guaranteed subset with
the existing rate/phase sweep. A finite sweep is a check on the bound and its
assumptions. The current timing certificate measures supplied waveforms.

Pair the first successful demo with a reproducible FPGA witness. The
[Humphrey project](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic)
reports CI checks of captured transactions against firmware hashes and peer
timing. For Metronome, bind the program and model revisions to the raw logic
trace, decoder result, clocks and pin map. A clock-aligned stimulus fixture can
also record the existing execution digest and compare it to the model over the
same interval. Use timing windows and independent decoding for asynchronous
peer captures. Keep RTL, routed simulation, FPGA and silicon evidence explicit.
