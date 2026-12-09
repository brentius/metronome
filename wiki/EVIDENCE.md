# Evidence acceptance report

## Metronome v5.0 evidence

Status 2026-12-09. The qualified Option B revision is `7784a2f1d828ac9f0e740e230b5fe8f9f139b10d` on
`metronome-v5.0`, over `b48b735` and the fallback tag `v4.0-fallback-20261207` (`b73d84f`). Under `src/`,
`b48b735` changed only the wire limit from `8b6f491`.
The v5 register and semantic delta is normative in
[SPEC_V2 §14](SPEC_V2.md#14-v5-additions-draft-2026-12-08-branch-metronome-v50). The evidence kinds are those of
section 1 below, and no kind stands in for another. `data/` is Git-ignored, so the `data/` reports named here exist in
the authoring checkout and are not in a fresh clone.

The Option B `md2_line.v` precomputes `tlt_m1` and `tlt_m2` against `c_mod` and `c_mod2`, then selects via
`eff_m2` for the running line and `mod2_selected(comm_start)` for start. It removes `start_mod`. `project.v` and
`md2_core.v`, including the Prototype B freeze-flop split, match `8b6f491`. The current SHA-256 digests are below.

- `src/md2_line.v` `bac2b9e17706d1153aee2a171466fcb20fce2939316b933a718fc8d19bdcb243`
- `src/project.v` `7e8ecf799913ecb569636049ae916d817f584aac2e9d73c80cb7715c8573ef54`
- `src/md2_core.v` `8e221599c85a5d5dd0a0b9303acd17da0359defbd554236869ae2c4d50ec714b`
- `src/config.json` `ed7e5803b771018a040e7ac3c8dcc85275dc6b8917342322fb5c20e1fa4d1e44`

The digests above use the recorded checkout line endings (CRLF for `config.json`, LF for the Verilog files).
Option B sets `GRT_DESIGN_REPAIR_MAX_WIRE_LENGTH: 150` µm. The archived source manifest records the CI copy's
LF-normalized `config.json` separately. The pre-route estimates are documented in the GDS-prep report §7.4–7.7
and the extracted results are below. [Source manifest](../data/raw/v5_rtl_eq_netlist_20261209/source_inputs.sha256)

### Frozen fallback: `v4.0-fallback-20261207`

The tag points at `b73d84f`. Its `src/` and `info.yaml` are identical to `1b9257d`, the baseline of the 2026-12-07
v4 checks.

| Evidence | Kind | Result | Source |
|---|---|---|---|
| v4 physical qualification, LibreLane 3.1.0.dev4 | STA, physical/precheck, gate-level | Build `v4feature45_20261117_central`: extracted setup slack at 16.667 ns +1.463 ns slow, +5.753 ns typical and +6.467 ns fast. Hold met in all three corners. Zero route DRC, LVS, antenna, slew and capacitance violations. Tiny Tapeout precheck passed and 214 routed simulation cases passed | [Metronome v4 qualification](#metronome-v4-qualification) below |
| v4 sources under LibreLane 3.1.0.dev8 (CI run `47935691546`, IHP PDK `e73adb40`) | CI, STA | Step 59 `OpenROAD.IRDropReport` stopped on `PSM-0069` (VPWR connectivity) after 80 `PSM-0043` shorts. All 80 shorts are Metal4 stripes crossing SRAM `OBS` bands between `VDD!` and `VDDARRAY!` pin segments. Post-route slow-corner setup failed: worst slack −2.016 ns, TNS −200.49 ns, 241 violations, all launched from the single `frz` flop (fanout 222). Typical +3.962 ns and fast +5.488 ns setup met. Hold met in all corners | `data/processed/v5_gds_prep_20261207/report.md` §1 and §3; raw `data/raw/tt_gds_v4_ci_47935691546/` |
| sigrok-cli external decoding | external oracle | 20/50 campaign families `PASS`. Four `VECTOR_LIMIT` cases from the original run (`can`, `swd`, `midi_program`, `dali_forward`) had their test vectors fixed and now pass on the model and full-chip RTL (1,530,508 RTL cycles, 0 mismatches) | [Competitive push](#competitive-push-items-2--4-2026-12-07) below |
| ASIClib v4 benchmark (`1b9257d`) | measured, calculated | `asiclib gen` 11.29 s. Lean compile of the generated model 234.81 s. Native step 316–721 cycles/s, about 6.3–10.6 min for 200,000 steps (calculated) | `data/processed/asiclib_bench_20261207/report.md` |
| ASIClib v2 gate-level counter batch triage | measured (external SMT) | Bitwuzla 0.9.1 returned UNSAT for the negation of all 8 counter-bit targets, at 0.187–1.625 s per query. The archived Lean batch, the full `rtl_eq_netlist` theorem and an EQY partition proof are still open | same report |

### Verified on Metronome v5.0

Option B local runs span 2026-12-08 and 2026-12-09 on Windows 11. Some started before the commit, with Option B
already present in the working tree. The source manifests and RTL digests tie those runs to the tested inputs.

| Evidence | Kind | Result | Source and limits |
|---|---|---|---|
| Model and replay-tool tests, Option B | model | `pytest code/tests/md2 code/host2/tests/test_judge_replay.py -q` **106 passed**. `python code/host2/judge_replay.py --quick` **7/7 demos passed** | The earlier baseline timings and model comparison are recorded in the GDS-prep report |
| 12 v5 scenarios, Option B full-chip lockstep | RTL-simulated (Icarus 14.0 devel, IHP behavioural SRAM) | `pytest code/tests/lockstep_v2/test_v5_features.py -k "not nec_nominal"`: **32 passed, 2 deselected** (12 model, 12 RTL lockstep, 4 audit-model and 4 RTL-audit cases). The 12 RTL scenarios compared **340,882** cycles on `uo_out`, `uio_out` and `uio_oe` every cycle, with **0 mismatches**. They cover TMMASK 0 and 1, NEC IR on MOD2 + LCT, direct TX→pad→RX at 15 and 30 Mbit/s, duplex, USB-FS, USB-FS bad, CAN, CAN bad, HDLC and BMC. **9/9** wire-mutation negative controls (across 8 scenarios) were rejected. Wherever instructions were counted, 0 core instructions ran during the payload. USB-FS used 2 instructions in total, both outside the payload, for the EOP | Demo report §1 and §3; Option B rerun `data/raw/v5_optb_verify_20261208/v5_demos/rtl/` (matching earlier `data/raw/v5_demos_20261207/rtl/`). Instruction counts come from the model trace, not from inside the RTL. The nominal-timing NEC case runs separately (next row) |
| NEC IR at nominal timing (`V5_NEC_NOMINAL=1`), `7784a2f` | RTL-simulated (Icarus 14.0 devel) against the model, external oracle (sigrok-cli 0.8.0-git-f44dd91) | **2 passed**, **4,470,353** cycles each, **0 mismatches** on `uo_out`, `uio_out` and `uio_oe`, **0 core instructions** (model count). A unit is 33,750 cycles or 562.5 µs at 60 MHz. `ir_nec` decoded address 0x59/0xA6 and command 0x16/0xE9 without time stretching. One shortened-space negative control per trace was rejected | One active-high baseband transmit frame, no 38 kHz carrier or timing annotation. [Option B nominal NEC report](../data/processed/v5_nec_nominal_20261208/report.md#option-b-confirmation-7784a2f) |
| Audit counterexamples, full-chip lockstep | RTL-simulated | 4 scenarios (`cfg_pipe_host_start_race`, `mod2_zero_wrap_65536`, `frozen_follow_sc_clear`, `frozen_replay_rewind_nv_clear`), **57,562** cycles in total (13,525–15,029 each), 0 mismatches. Each reads the previously diverging state back over SPI | `data/raw/v5_optb_verify_20261208/v5_demos/rtl/v5_audit_*_summary.json` (matching earlier `v5_demos_20261207/rtl/`); SPEC_V2 §14.7 |
| External protocol decoders on RTL pin traces | external oracle (sigrok-cli 0.8.0-git-f44dd91) | **3/3** decodes logged exit 0. `usb_signalling` + `usb_packet`: SYNC, PID DATA0, data `FF FF 00 05`, CRC16 0xFC3F, 5 stuff bits, EOP. `can` at 1 Mbit/s: identifier 0x2A3, DLC 2, data 0x00 0x78, CRC-15 0x5FEE, end of frame. `ir_nec`: address 0x59/0xA6, command 0x16/0xE9 | Demo report §1 and §3. The VCDs are written from the RTL pin trace. This NEC case runs 75x faster than nominal (see the nominal-timing row). ACK is NACK on CAN because no other node is present. There are no electrical timing checks |
| Option B v2, v3 and v4 lockstep scenarios, freeze/v3 mutants | RTL-simulated and model | `test_lockstep_v2.py` **27/27 passed** (16 serial + 4+4+3 sharded). `mutate_v3.py` **11/11 KILLED** | GDS-prep report §7.7 and `data/raw/v5_optb_verify_20261208/lockstep_v2_optb/summary.txt` |
| Option B lint, configuration split and CDC tests | RTL lint, RTL-simulated, structural | `test_blocks.py -k verilator_lint` passed **3** define sets (default, `-DSIM`, `-DUSE_IHP_SRAM`), 0 `%Warning`. `test_cfg_split.py` + `test_cdc.py` **14 passed** | GDS-prep report §7.7 and `data/raw/v5_optb_verify_20261208/` |
| `xinit` flop inventory and power-up simulations, Option B | RTL-simulated and structural (Icarus + Yosys) | `pytest code/tests/xinit` **25 passed** (inventory and 24 power-up/X-propagation cases) | GDS-prep report §7.7 and `data/raw/v5_optb_verify_20261208/xinit.log` |
| v4 regressions on Option B | RTL-simulated against the model (Icarus 14.0 devel, IHP behavioural SRAM) and model | **421 passed, 0 failed, 1 skipped, 1 xfailed**. **2,106,803** compared full-chip RTL cycles across 11 simulations, **0 mismatches**. OpenOCD **3/3** (235,260 cycles, IDCODE `0x4D455401`), Score **365 passed** (6 RTL runs), auto-learner **45/45** (model only), flagship demos **8/8** (4 RTL runs, 910,723 cycles) | Slow Wiegand skipped. HDLC G6 remains an expected failure for frames ending in five consecutive data ones. The run started on the Option B working tree and recorded the same RTL digest through the advance to `7784a2f`. [Option B v4 regression report](../data/processed/v5_optb_v4_regs_20261208/report.md) |
| Option B `md2_line` baseline equivalence | formal (Yosys 0.70+190) | Defined 2-state inputs. `equiv_lct0` **578/578** cells proved, `equiv_lct1` **603/603**, negative control rejected with **11** unproven | GDS-prep report §7.7 and `data/raw/v5_optb_verify_20261208/equiv_*.log`. Under 4-state evaluation with unknown `MOD2_SEL` and both moduli above the taps, baseline `tlt=3'bxxx` and Option B `tlt=3'b111`. `xinit` passed **25/25** |
| Option B Hardcaml twin of `md2_line` | RTL-simulated, formal (local Yosys, EQY/SBY with Yices) | `directed_tb` **438 checks**. `--self --eqy --eqy-negative` proved **610/610** Yosys cells and **112/112** EQY partitions, killed **8/8** mutants and rejected the EQY negative control. `--proxy --eqy` proved **536/536** Yosys cells and **105/105** EQY partitions, killed **8/8** mutants. Positive EQY runs had **0 warnings**. `check_scores.py` **PASS** | GDS-prep report §7.7 and `data/raw/v5_optb_verify_20261208/hardcaml_sync/`. The proxy is a hand transcription of `code/hardcaml/lib/md2_line.ml`. [Linux CI result below](#option-b-hardcaml-linux-ci) |
| Hardcaml Linux CI, run `48085480752` on `b48b735` ([workflow](../.github/workflows/hardcaml.yaml)) | CI: OCaml build and Cyclesim, formal (Yosys 0.71+218, EQY), RTL-simulated | **PASS.** Job `harness` (2m7s): 438 Icarus checks, self Yosys 619/619 and EQY 110/110, proxy Yosys 545/545 and EQY 103/103, 8/8 mutants rejected in each. Job `hardcaml` (20m50s): OCaml 5.2 (5.2.1) build, 25 Cyclesim and 4 Score DSL tests, rendered scores equal the goldens, and `src/md2_line.v == emitted/md2_line_hc.v` with **278/278** `$equiv` cells, **8/8** mutants rejected and Linux native EQY **99/99** partitions proved, **0** warnings | Raw artifacts and full log in `data/raw/hardcaml_ci_48085480752/`. Covers the `md2_line` module only. The mutant checks on the emitted Verilog use the Yosys flow. The 0 warnings refers to the emitted-Verilog equivalence logs; the workflow itself reports a Node.js deprecation notice |
| Local synthesis replica of LibreLane 3.1.0.dev8 step 06, `8b6f491` | synthesized (local Yosys 0.70+190, Liberty mapping, CI keep emulation) | **26,382 cells, 359,574.1632 µm²**, of which 62,999.5968 µm² (17.52%) is sequential. That is +865.8 µm² (+0.24%) over the 358,708.4 µm² 7-flop replica. `check` reports 0 problems. **2,462 physical `dlhrq_1` latches**, all named `*.u_l`, so the `{*u_l/D}` SDC exception covers 100% of them. This compares with 2,468 logical configuration bits: the 6 missing latches are `LINE.V5[7:5]` (`LCT_EN`, `LCT_MODE`) on lines 2 and 3, which the RTL ignores (`HAS_LCT = l < 2`), so lines 0/1 have 250 latches each and lines 2/3 have 247 | GDS-prep report; raw `data/raw/v5_yosys_replica_20261208/v5_11frz_final/`. Not a CI, placed or timed result. The v4 calibration of this replica showed −1.1% cell drift from ABC version differences |
| Replicated `frz` tree, `8b6f491` | synthesized (same replica) | All **11** replicated freeze flops survive with distinct outputs. Q fanout: `c0` 47, `c1` 50, `th` 51, `units` 49, `ctl` 19, `mem` 57 (maximum), `out` 15, lines 0..3 5/4/7/3. The largest replica fanout was 215 with the 7-flop split. `frzd`, a separate flat flop and not a replica, has fanout 67 | `v5_11frz_final/frz_fanout.txt`; GDS-prep report §5 for the 7-flop figure. Fanout counts are pre-placement and do not show timing closure. The post-route result is in the CI row below |
| SRAM power-grid view transform | calculated against the local PDK LEFs, checked against the LibreLane 3.1.0.dev8 source | The plugin opens all 64 (256x64) and 32 (512x32) shared `VDD!`/`VDDARRAY!` columns, and leaves 0 Metal4 `OBS` inside any corridor. Pinned LEF digests match | GDS-prep report §1. The GDS digest half was not exercised locally; CI run `47983099250` passed IR-drop connectivity with this view |
| Interim physical results, `gds` CI run `47983099250` on `8b6f491` (LibreLane 3.1.0.dev8, IHP PDK `e73adb40`) | CI: STA, physical, IR-drop analysis | All 73 flow steps ran and wrote `final/`; **the run failed** on slow-corner setup. IR-drop analysis completes with VPWR and VGND fully connected: worst **0.219 mV** VPWR and **0.188 mV** VGND chip-wide (both at filler cells), and at most 0.074 / 0.080 mV on SRAM instance nodes. Netgen LVS clean, routing DRC **0**, antenna **0**, max slew and capacitance violations **0**, hold met in all corners. Setup at 16.667 ns: `nom_typ` **+4.221 ns** and `nom_fast` **+5.637 ns** met; `nom_slow` **−1.236 ns** with 12 violations (not met). **0** violations launch from `frz` or `frzd`. The **226** Magic overlap warnings all lie in SRAM macro `OBS`, none within 0.21 µm of SRAM Metal4 drawing (checked horizontally against the final GDS) | GDS-prep report §6; raw `data/raw/tt_gds_v5_ci_47983099250/`. One max-fanout violation on a clock-tree leaf (9 against 8). IR drop uses default source placement and activity. Magic and KLayout DRC did not run and `precheck` and `gl_test` were skipped. Results belong to this layout, built before the `src/config.json` change |
| GDS CI run `48085480881` on `b48b735`, `GRT_DESIGN_REPAIR_MAX_WIRE_LENGTH: 0` (LibreLane 3.1.0rc1, Yosys 0.71, IHP PDK `e73adb40`) | CI: STA, physical, IR-drop analysis | **FAILED** at 60 MHz (16.667 ns). Slow 1.08 V / 125 °C setup worst slack **−1.229 ns**, TNS **−11.930 ns**, **30** violations (12 MOD2 `fired`, 18 `g_s[0].u.pos[7]`). Max-slew violations **2,221 / 247 / 69** (slow/typ/fast), and **15** SRAM `A_DOUT` max-cap violations (0.074–0.112 pF against 0.064 pF). Netgen LVS clean, detailed routing **0 DRC in 10 iterations**, IR drop **0.480 mV VPWR / 0.192 mV VGND**, standard-cell area **488,395 µm² (51.84%)** | GDS-prep report §7; raw `data/raw/tt_gds_v5_ci_48085480881/`. Tiny Tapeout `precheck` and `gl_test` were skipped. The LibreLane and Yosys versions also changed between runs |

### Option B Hardcaml Linux CI

Run [`48204384955`](https://github.com/brentius/metronome/actions/runs/48204384955) passed in **4m53s** at `7784a2f`.
OCaml 5.2.1 and Hardcaml v0.17.0 built the twin using Dune 3.25.0, passed **25 Cyclesim** and **4 Score DSL tests**,
and emitted Verilog and matching Score goldens. Linux Yosys 0.71+218 and native EQY from OSS CAD Suite 2026-12-08
proved the line-unit comparisons below. [Hardcaml CI report](../data/processed/hardcaml_20261207/report.md#option-b-linux-ci-48204384955-2026-12-09)

| Mode | Yosys cells proved | EQY partitions proved | Positive EQY warnings | Yosys mutants rejected |
|---|---:|---:|---:|---:|
| Self | 610/610 | 112/112 | 0 | 8/8 |
| Proxy | 536/536 | 105/105 | 0 | 8/8 |
| Newly emitted Hardcaml Verilog | **272/272** | **104/104** | 0 | 8/8 |

Icarus `directed_tb` reported **438 checks, 0 errors**. `check_scores.py` passed for the checked-in and emitted UART,
SPI and HDLC scores. The self-EQY negative control found three counterexamples for `ignore_tmmask`. The workflow logs
include a Node.js deprecation notice. Tiny Tapeout [RTL `test` `48204384925`](https://github.com/brentius/metronome/actions/runs/48204384925)
and [datasheet `docs` `48204385064`](https://github.com/brentius/metronome/actions/runs/48204385064) also passed on `7784a2f`.

### Option B routed physical checks

In [GDS CI `48204384969`](https://github.com/brentius/metronome/actions/runs/48204384969) at `7784a2f`, the `gds`
(`147964455781`), `precheck` (`148019985073`) and `gl_test` (`148019985319`) jobs **passed**. Precheck passed
**10/10** checks with **0 SG13CMOS5L DRC items**. The gate smoke test reported `PASS=1` and **159,376.958 ns** of
simulation. The workflow concluded `failure` because the optional `viewer` job (`148019985054`) received HTTP
404 from GitHub Pages, which was disabled. [GDS-prep report §8](../data/processed/v5_gds_prep_20261207/report.md#8-option-b-passing-ci-gds-run-48204384969-sign-off-metrics-2026-12-09)

Extracted STA used LibreLane 3.1.0rc1 and IHP-Open-PDK `e73adb40` at **16.667 ns** (nominal **60 MHz**).
All three corners had **0 setup, hold, max-capacitance and max-fanout violations**, and all **12 MOD2 `fired`** and
**12 S0 `pos`** endpoints had positive slack. The `{*u_l/D}` exception resolved to **2,462** latch D pins under
the configuration-write spacing assumption (A3). [Final metrics](../data/raw/tt_gds_v5_ci_48204384969/GDS_logs/runs/wokwi/final/metrics.json)

| Corner | Worst setup slack (ns) | Worst hold slack (ns) | Max-slew violations |
|---|---:|---:|---:|
| Slow | +0.428118 | +0.518833 | 14 |
| Typical | +4.698766 | +0.225774 | 8 |
| Fast | +5.926480 | +0.051899 | 8 |

- **STA slew caveat.** Eight violations are common to all corners on `u_dmem.u_sram/A_BM[31:24]`, and six
  additional slow-corner violations are on standard-cell pins. The flow bypassed the slew checker for these
  corners via `MAX_SLEW_VIOLATION_CORNERS=[""]`.
- **Magic extraction caveat.** The run reported **226** illegal overlaps involving SRAM LEF obstructions under PDN
  straps. `ERROR_ON_ILLEGAL_OVERLAPS=false` let the flow continue. Detailed routing reported **0 DRC** and
  **0 antenna violations**. Netgen LVS reported `Circuits match uniquely`. Independent Tiny Tapeout KLayout DRC
  checked the published GDS.
- **Area and estimated power.** **528,743 µm²** standard-cell area, **56.1244%** standard-cell utilization,
  **65.7873%** total utilization, **90,409** instances. Worst static rail drops were **0.41123 mV VPWR** and
  **0.168218 mV VGND**. The typical power estimate was **9.795 mW** under the flow's activity assumptions.
- **Artifact identity.** `final/` and `tt_submission/` copies are byte-identical for the netlist
  (`20492b73f26e1cfdf0b5e864c66e866f95a768966aa4a6262cd6dc8e6983c6dd`) and GDS
  (`30a358fb53cfd7cad7ee57795e15381e01a047dbc027602bff734aafc79ee5ed`).
  [Artifact SHA-256 manifest](../data/raw/v5_rtl_eq_netlist_20261209/ci_artifacts.sha256)

### Option B routed simulation, CDC and equivalence

- **Routed simulation against `metronome2`.** **38/38** primary runs passed with **0 mismatches across 1,058,427
  compared cycles**. Zero delay contributed 11/11 runs and 312,321 cycles. Typical, slow and fast SDF each
  contributed 9/9 runs and 248,702 cycles. Three fresh-process USB-FS SDF replays matched the corresponding
  batched captures byte for byte and are outside the primary totals. The zero-delay pad traces decoded in
  sigrok-cli as USB DATA0 `FF FF 00 05`, CAN `0x2A3` with `00 78`, and NEC address `0x59/0xA6` with command
  `0x16/0xE9`. The NEC decode uses a **75×** time-stretched VCD. [Routed GL/SDF report](../data/processed/v5_gl_sdf_20261209/report.md)
- **Icarus SDF limits (A4/A5).** The testbench zero-initializes the behavioural SRAM arrays. The converted SDF
  retains top-port interconnect and standard-cell path delays, omits SRAM timing and internal cell-to-cell
  `INTERCONNECT`, and yields **4,076** expected unsupported `TIMINGCHECK` warnings per annotation. The checker
  compares settled pin samples, so sub-cycle behaviour outside the sampling point is outside its scope.
  [Annotation limits](../data/processed/v5_gl_sdf_20261209/report.md#icarus-annotation-and-a4-limits)
- **Routed CDC.** `cdc_check.py` found **16/16** two-stage input synchronizers, **2** raw-reset sinks, **32**
  waivers traced to AND gates driven by synchronized reset, and **0** exceptions. This is a structural analysis.
  [Post-route CDC report](../data/processed/v5_rtl_eq_netlist_20261209/report.md#1-routed-input-and-reset-cdc)
- **Routed formal scope.** SAT induction proved **34/34** reset and input-synchronizer bits, the replay of
  **4/4** EQY-generated partitions passed, and a swapped-bit negative control generated a counterexample.
  **Whole-chip RTL-to-routed-netlist equivalence is inconclusive.** The mapped Yosys run timed out at **300 s**,
  and EQY stopped during partitioning with Windows stack overflow `0xC00000FD`.
  [Post-route equivalence report](../data/processed/v5_rtl_eq_netlist_20261209/report.md#3-proof-results)

### Lean proofs of v5 pin-level behaviour

The [Lean model](../formal/asiclib_v5/README.md) was regenerated from Option B RTL using ASIClib `2cc9169`, Lean
4.35.0 and Yosys 0.70+190. The [manifest](../formal/asiclib_v5/lean/MetronomeV5/Model.manifest.json) records
`source_sha256` `ac5f7213d9515387de47844410d4c756126bdcf869d6e1063a7d48a467a73abc`. Generation took **14.2 s**
and produced **14,335** IR nodes, **2,733** register and latch fields, **3** memories and **3,887** register bits. The
[asiclib_v5.py](../formal/asiclib_v5/asiclib_v5.py) wrapper clears the instance-level `keep_hierarchy` attribute on
`md2_freeze_ff`, which the unmodified tool does not. Three end-to-end theorems drive the chip pins and load it over
SPI. `lake build` ran **67 jobs**, exited 0, and the proofs contain **0 `sorry`/`admit`**.

| Theorem | Statement | Checks beyond the proof |
|---|---|---|
| [TmmaskProof](../formal/asiclib_v5/lean/MetronomeV5/TmmaskProof.lean) (8,267 cycles) | An early follower edge sets `TAPMISS` and `ERRSUM[2]` when `TMMASK = 0` and neither when `TMMASK = 1`; write-1-to-clear then reads 0 | The Lean stimulus is byte-identical to the Python harness's. A mutant model from RTL with the `TMMASK` term deleted fails the check |
| [Mod2Proof](../formal/asiclib_v5/lean/MetronomeV5/Mod2Proof.lean) (4,597 cycles per case) | Exact output waveform: four **8-cycle** pulses with `MOD2_SEL` off and four **13-cycle** pulses with it on, with **0 core instructions** (no program is loaded) | Python cross-check below |
| [LctProof](../formal/asiclib_v5/lean/MetronomeV5/LctProof.lean) (13,453 cycles per case) | NRZI loopback through LCT0/LCT1: the stuffed case receives `0xFE` with `LCTERR` clear; the illegal unstuffed case receives `0x7E` with `LRT1.STAT` reading `0x02`, `0x02` after clearing only `TAPMISS`, then `0x00` after clearing `LCTERR`. **0 core instructions** | Python cross-check below |

The Python cross-checks returned `MATCH`. Phase 3A stimulus (8,267 cycles per TMMASK value) was byte-identical to
the Python harness. Phase 3B matched all **36,100** cycles × 7 pins, with 0 core instructions in the Python runs. The
four regenerated Lean CSVs also match the original Phase 3B CSVs byte for byte. `#print axioms` lists `propext`,
`Quot.sound` and the `native_decide` axioms, with 0 `sorryAx`. See the Option B regeneration section of
`data/processed/asiclib_v5_phase3b_20261208/report.md` and raw logs in `data/raw/asiclib_v5_optb_20261208/`.

The proofs cover bounded waveforms from the generated model's all-zero state. `native_decide` trusts the Lean compiler
and C toolchain. **`asiclib rtl-equiv` ran and exited 0 with `SKIPPED (memories, 0.0 s)`**. ASIClib `2cc9169` skips
designs with SRAM memories or clock gates. RTL-to-model fidelity rests on the generator and Python cross-checks.

### Pending for Metronome v5.0

| Item | Status |
|---|---|
| Whole-chip RTL-to-routed-netlist equivalence | **Inconclusive**. Extracted reset and synchronizer cones proved. The full mapped run and partitioning remain open. |
| Silicon and RP2350 board bring-up | **Pending**. Fabricated silicon and RP2350 demo-board measurements are pending. The competition submission deadline is 2027-01-18. |

## Metronome v4 qualification

The selected build is `v4feature45_20261117_central`, with 45% placement
density and a 6 ns post-global-route setup repair target. The physical inputs
were frozen from `metronome-v4.0` over `e8f669f` for this run.

| Evidence | v4 result |
|---|---|
| Extracted OpenSTA at 16.667 ns | Setup slack +6.467 ns fast, +1.463 ns slow, +5.753 ns typical. Hold slack +0.081 ns fast, +0.486 ns slow, +0.228 ns typical. The D24 multicycle exception covered 2,112 latch data pins in each corner. |
| Physical qualification | Zero reported route DRC, LVS, antenna, slew and capacitance violations. Tiny Tapeout precheck and gate smoke passed. Flow: LibreLane 3.1.0.dev4, Tiny Tapeout tools `9d13ff3e`, IHP CMOS5L PDK `89d42ee6`. |
| Routed simulation | 214 selected cases passed: 29 zero-delay lockstep, 45 three-corner SDF lockstep, 80 compiled Score and 60 protocol cases. The initial Score launch missed a spec fixture. The four passing reruns used the same routed netlist and SDF files. |
| Resident UART demo | The 243+233-word program passed full-chip RTL and zero-delay routed gate lockstep at 24 clocks per bit. The [115200 baud board recipe](../code/host2/transcribe/README.md#resident-uart-demonstration) has cycle-model and independent codec evidence. Hardware measurements are pending. |

The basis is the [frozen physical source archive](../data/raw/v4_feature_checked_20261117/central.tgz)
with SHA-256 `07607e3d1d07897a19e85be86e6fcd39a195347d3762f021e57f83bc6935f69d`.
The hardware sources match the current centralized design after line-ending
normalization and the removal of two unused split-bank constants. The
[physical report](../data/processed/v4/phase1/report.md) links the local
compact archives and the native archive on the retained volume. Consult
the [extracted STA samples](../data/raw/v4_layout_closeout_20261118/sta_samples.json)
and [routed regression audit](../data/raw/v4_layout_closeout_20261118/regression_audit.json)
for the corner details and case counts. SDF coverage omits SRAM timing and
interconnect delays. Icarus leaves timing checks unenforced.

### Live learning and concurrent bridging

The Manchester learner configures its output bit rate and polarity from a
known training word, then sends a fresh byte. The UART-to-SPI bridge stores
four received bytes in SRAM and forwards them while UART reception continues.
The firmware uses the existing v4 RTL. Both scenarios have cycle-model and
full-chip RTL lockstep results from real SPI image loads. The board recipes
give wiring and stimulus for future hardware runs. [Manchester recipe](../code/host2/transcribe/README.md#resident-manchester-demonstration),
[bridge recipe](../code/host2/examples/uart_spi_bridge_board.md),
[lockstep scenarios](../code/tests/lockstep_v2/README.md#manchester-learning-and-uart-to-spi-bridge)

### UART execution digest

Lean checks the UART waveform and SPI digest for three payloads under an
exact 24,960-clock schedule. The same signatures appear on actual MISO in
full-chip Icarus simulation with IHP behavioral SRAM. The board runner
replays the schedule with manual clock pulses. Silicon measurements are
pending. [Proof, simulation and board procedure](../code/tests/digest/README.md)

### Competitive push Items 2 & 4 (2026-12-07)

All checks below ran on the frozen `src/` RTL at baseline `1b9257d` (`metronome-v4.0`); none add gate-level, STA, or silicon hardware evidence.

| Area | Kind | Verified result | Files and limits |
|---|---|---|---|
| `sigrok-cli` independent decoding | external oracle over model & RTL-simulated VCDs (`Icarus 14.0`, IHP SRAM) | Current decoder-backed classification (`sigrok-cli 0.8.0-git-f44dd91`): **20/50** campaign families `PASS` (plus `uart_spi_bridge`), **3** `DECODER_LIMIT` (`tdm_pcm_short_frame`, `microwire_93c46_write`, `qspi_dual_io_fragment`), **0** `VECTOR_LIMIT`, **27** `NO_SIGROK_DECODER`. This combines two runs. **Original 55-case run:** 16 `PASS` and **4** `VECTOR_LIMIT` (`can`: no recessive bit before SOF; `swd`: idle clocks high instead of low; `midi_program`: no mark before the first start bit; `dali_forward`: inverted Manchester polarity); 55 model VCDs, 34 RTL VCDs (8,280,882 cycles identical to model), 11/11 negative controls detected (2 blind spots documented); full suite reported 163 passed. **Follow-up:** the four test vectors were fixed and only those four were re-run on model and full-chip RTL: all `PASS` on both, 0 pin mismatches over 1,530,508 RTL cycles, `can_data_bit` control detected, `can_crc_bit` and `swd_request_parity` blind spots confirmed. The other 46 families were not re-run; `src/` did not change. | [code/tests/sigrok/](../code/tests/sigrok/), raw [original run](../data/raw/sigrok_20261207/run1/manifest.json) and [4-case re-run](../data/raw/sigrok_20261207_fix4/manifest.json). The [sigrok report](../data/processed/sigrok_20261207/report.md) describes the original run only. Window trimming (the re-run `can` decode does not match on the untrimmed run from reset), pre-program idle pull-ups and lack of electrical timing checks apply. Earlier gate-level/SDF campaign results for `can` and `swd` used the previous vectors. |
| Unmodified OpenOCD live JTAG co-sim | external tool (`openocd 0.12.0+dev` `remote_bitbang`) over cycle model & live full-chip RTL (`Icarus 14.0`, IHP SRAM) | 3/3 passed (`code/tests/openocd`): 16-state TAP (`jtag_tap.mas`, 88+13 words, 0 static errors) discovered `IDCODE 0x4d455401`, passed `BYPASS` (`0xa5`→`0x4a`), read/wrote 32-bit `USERDATA` (`0xcafebabe`, `0x12345678`), pause/resume, TAP reset persistence, negative IDCODE mismatch exit 1; 235,260 RTL cycles matched model with 0 mismatches and `ERRSUM=0x00`. | [jtag_tap.mas](../code/host2/examples/jtag_tap.mas), [openocd report](../data/processed/openocd_20261207/report.md). Simulation only; 32 chip clocks per bitbang step. |
| Hardcaml twin of `md2_line` & `.score` DSL | authored / statically audited OCaml; local Yosys/EQY harness + RTL & codec checks | Local checks passed: Yosys self-equiv (495 `$equiv` cells), EQY (80/80 partitions), hand-transcribed proxy equiv (443 `$equiv` cells, 73/73 partitions), 6/6 injected-bug rejections + EQY negative control, 226 Icarus checks on gold RTL, 3/3 golden `.score` outputs match `code/score/lib`. | [code/hardcaml/](../code/hardcaml/), [hardcaml report](../data/processed/hardcaml_20261207/report.md), [CI workflow](../.github/workflows/hardcaml.yaml). The v4 checkpoint used the local harness. See the [Option B Linux CI result](#option-b-hardcaml-linux-ci) for the later OCaml build, Cyclesim and emitted-Verilog proof. |
| `scorec` gaps C2/C4/C5 & 6-role RTL lockstep | compiler + cycle model + full-chip RTL lockstep (`Icarus 14.0`, IHP SRAM) | Generated senders now compile `stuff` + NRZI `differential` (`hdlc/sender`, `nrzi`), fixed-width duplex (`jtag/probe`), and shared-wire generated protocols (`shared_gen.py`: `onewire/master`, `mdio/sta`, `swd/host`); I2C images byte-identical vs `1b9257d`. Suite passed **386 passed, 1 skipped** (opt-in Wiegand), **1 xfailed** (HDLC G6) + `test_hostin_phase.py` **9 passed**; all 6 RTL lockstep tests passed (incl. archived nominal 12.5 kHz 1-Wire 590,116 cycles). | [shared_gen.py](../code/scorec/scorec/shared_gen.py), [test_compiled_gaps.py](../code/tests/scorec/test_compiled_gaps.py), [scorec report](../data/processed/scorec_gaps_20261207/report.md). Receivers/followers/shared-bus `stuff`/`differential` and non-I2C followers stay `E-UNSUPPORTED`. |
| Adversarial multi-protocol learner & tri-protocol hub | cycle model + full-chip RTL lockstep (`Icarus 14.0`, IHP SRAM) | `fw_auto_learn.py` (185+8 words, 0 static errors): **45/45** model tests (UART + Manchester classify/learn/reply, 23 silent rejects with `HOST.OUT` codes, 4 no-reset glitch recoveries, protocol switching). `tri_protocol_hub.mas` (57+8 words): UART RX + SPI controller w/ `HOST.IN` MITM XOR fault injector + 200 kbit/s Manchester beacon concurrent on one image. Full-chip RTL lockstep passed (`test_flagship_demos_v4.py`: 53/53 archived incl. 4 RTL runs 195k–240k cycles, 0 mismatches, `ERRSUM=0x00`; 5/5 main rerun). | [fw_auto_learn.py](../code/host2/transcribe/fw_auto_learn.py), [tri_protocol_hub.mas](../code/host2/examples/tri_protocol_hub.mas), [demos report](../data/processed/demos_v4_hardened_20261207/report.md). Learner limited to runs < 256 clocks (`>= 235 kbaud` UART, 16–120 clk half-cell) and 3,500-clock `REARM_GAP`. |

### Lean proof of the v4 configuration write port

| Evidence class | Result on RTL revision `b7b4068` | Boundary |
|---|---|---|
| Theorem proving, Lean 4.35.0 with Yosys 0.70+190 extraction | The arbiter and write stage match the specification at every sampled cycle, for arbitrary two-state payloads. Their Lean trace proves write spacing after reset and host-byte delivery within one cycle. Five HDL mutations failed equivalence and one broken connection failed the top-level wiring check. | The cut runs from the arbiter request ports to the latch-bank inputs. Host delivery assumes spaced strobes and reset remains released through delivery. Yosys elaboration and the RTLIL adapter are trusted. |
| Independent RTL induction and RTL/model evidence | The v4 arbiter induction, its three mutation cases, 23 v4 model checks and the full-chip `v4_config_write` lockstep case passed. | The lockstep run used Icarus 14.0 devel and the IHP SRAM behavioral models. |
| Theorem proving, host write-strobe cone, Lean 4.35.0 with Yosys 0.70+190 extraction | The extracted registered `wr`/`bitc` transition matches SPEC Â§9, a write forces the next bit count to zero, and bit count â‰  7 excludes a write. Adjacent strobes in cycles `n+1`/`n+2` are impossible. The chip-top `cfg_host_now` is exactly `u_host.wr & in_cfg & cfg_address_is_live(ha)`, which discharges `Config.SpacedHost` and applies the configuration service theorem. Two host mutations and one top-filter bypass mutation failed the expected layer; the six earlier configuration mutations were retained. Selected rerun: 23 v4 model checks, `v4_config_write` and `spi_target` lockstep, 25 passed. | The host cut starts at sampled `rst_n`, `sck`, `sck_p` and `cs_n` and ends at the next `wr`/`bitc`; `st` and `is_rd` are free inputs. Composition starts in `Host.resetState` so the arbitrary power-up cycle 0 is covered. SPI pin timing, byte framing, payload content, synchroniser analog behaviour and physical timing are outside the cut. Yosys and the RTLIL adapter are trusted. |
| Theorem proving, host and core configuration address decode, Lean 4.35.0 with Yosys 0.70+190 extraction | For all 16-bit addresses the elaborated host `in_cfg & cfg_address_is_live(ha)` and core `cw_is_cfg` equal "in the 0x2000–0x21df window and the elaborated `u_cfg` mask byte at the offset is non-zero". The kernel checks the maximal 284 non-zero bytes of the 480-byte, 2112-bit mask against the `MASK` parameter; the adapter checks each non-zero byte has a `we1`-enabled gate with an `addr1`-only select and exactly its latch set. Boundary facts: 0x2000 and 0x21d7 live, 0x201d a hole, 0x20d0 partial 0x03, 0x21df indexed but mask-zero, 0x21e0 out, 0x1fff wrapped. The host/core arbiter addresses are checked as `a_cfg[8:0]`/`cw_pending_addr[8:0]`; the offset is proved below 512. Four new mutants (permissive line decode, core address-bit swap, non-live mask byte, core address wiring) failed the decode layer; the nine earlier mutants were retained. | The `bv_decide` theorems (two full-address equalities, interval/flag equivalence, offset bound) use Lean's native LRAT certificate checker, the only trust added beyond Yosys and the RTLIL adapter. The window alignment and span are checked preconditions. The cut covers address decode and implemented mask bits, not payload, latch visibility or physical timing. |

See the [Lean proof runner](../lean/README.md), [captured proof input](../data/raw/lean_v4_20261118/proof/baseline.lean),
[host proof input](../data/raw/lean_host_v4_20261118/proof_final3/baseline.host.lean)
and [regression results](../data/raw/lean_v4_20261118/pytest.xml). The host
run console, manifest and JUnit XML are under
[data/raw/lean_host_v4_20261118](../data/raw/lean_host_v4_20261118/README.md).
The address-decode sources, mutation logs and tool versions are under
[data/raw/lean_decode_v4_20261118](../data/raw/lean_decode_v4_20261118/).

## Earlier qualification and methods

Status: 2026-11-16, branch `metronome-v3.0`, uncommitted tree over `refs/v3-baseline/20261116` (7a8bdb9, itself over
HEAD e8f669f). Owner: Track D. This page never lets one kind of evidence stand in for another: every row names its kind,
the exact files, the revision it ran on, and the assumptions that bound the claim. Rows marked **TBD** or **none** are
not claimed.

**Final campaign update, 2026-11-16 22:07 UTC:** v3 physical run `v3r1_20261116T1655` finished21:38:57UTC with all configured stages passed. See [the v3 report](../data/processed/v3/physical_r1_20261116/report.md) and `data/raw/v3_final_20261116T2205/`: native three-corner STA, KLayout DRC/precheck, LVS, TT GL1/1, GL25/25, SDF39/39, Score80/80, protocols60/60. Both frozen438-file source trees and2488 original pipeline output hashes were revalidated. Software retains one documented HDLC G6 xfail; its strict aggregate is failed, not all-pass. The `hazard` UART-TX BMC task (all delays0..11, without SAFE's delay2 exclusion) passes at depth200 on the final v3 source. Earlier F1/F2 results below describe the pre-fix baseline. No hardware or complete SDF signoff claim is added.

## 1. Evidence kinds (strongest to weakest, and what each does not give)

| Kind | Means | Does not mean |
|---|---|---|
| **proved** | k-induction (unbounded) with SymbiYosys/bitwuzla on a unit, properties written from SPEC, non-vacuity by cover tasks and planted mutants | anything about other units, or the full chip |
| **bounded-proved** | BMC of the full chip RTL to a stated depth, symbolic inputs as stated | behaviour beyond the depth or outside the stated input space |
| **exhaustive on model / RTL** | every encoding in a stated enumerated set, RTL and model compared every cycle | encodings outside the set (the 2^64 word space is sampled, not covered) |
| **lockstep RTL** | RTL and Python reference model compared on every pin every cycle for the listed scenarios | completeness; shared misreadings of SPEC (D32 happened) |
| **model** | cycle-level Python model plus independent decoders written from the standards | anything about the RTL |
| **gate-level** | zero-delay simulation of the routed netlist with the IHP cell models | timing |
| **SDF** | gate-level simulation with typ/slow/fast delay back-annotation | complete timing: SRAM and interconnect not annotated, TIMINGCHECKs not enforced, pins sampled 8 ns after the edge |
| **STA** | OpenROAD post-route setup/hold, three corners | the clock as supplied by the board, or anything functional |
| **synthesized / structural** | Yosys area, structural netlist checks | placement, timing, function |
| **hardware** | **none exists.** No silicon, no FPGA, no RP2350 board measurement | |

Revisions used below: **r4b** = `ce37924` RTL (qualified physical run `metronome-v2-b-r4b_20261113T1143`, archive
`data/raw/r4b_only_20261113T1438/`); **v2 working tree** = `refs/v3-baseline/20261116`; **v3** = `metronome-v3.0` working
tree (Track A bundle, uncommitted). r4b physical evidence does **not** cover the v3 RTL or the external timing edits to
`project.v`, `md2_acc.v`, `md2_lfsr.v` made after r4b.

## 2. Standing assumptions (stated once, referenced as A1..A7)

| # | Assumption | Where it matters |
|---|---|---|
| A1 | **Input synchroniser latency.** A level on a raw input in cycle t is `PIN` in t+2 (two flops, `s1`,`s2`); an edge needs `sp` (t+3). Pad, board and RP2350 skew are not modelled. | every input-reacting claim (UART/SPI/I2C receive, listener, live-pin tables) |
| A2 | **Clock.** Nominal 60 MHz, 16.667 ns; r4b slow-corner STA passes at that period (setup +2.284 ns). Tolerance of the supplied clock (RP2350 PLL/jitter) is not measured; protocol-rate claims scale with the real clock. | all rate claims, STA |
| A3 | **Configuration-write spacing (D24).** No two configuration writes in consecutive cycles; SPI gives >= 128 cycles per byte at SCK = clk/16 by construction (`image.min_write_gap_cycles`). `src/project.sdc` has a 2-cycle multicycle path to the latch D pins valid only under this rule. A write in the two cycles after `rst_q` rises is ignored. The host loader contract (section 4, row L1) enforces the rest in software. | latch write path, loader |
| A4 | **SDF limits.** SRAM timing and internal cell-to-cell interconnect are omitted from the v5 SDF replay. Icarus skips TIMINGCHECK enforcement. Pins are sampled 8 ns after the rising edge. See the run-specific annotation limits. | all SDF rows |
| A5 | **Memory power-up.** Lockstep, gate-level and the ISA sweep zero the SRAM arrays at time 0; silicon powers up unknown. The compiled-program BMC does **not** assume zero (program words are written in full; data RAM and unreached program words are unconstrained). | lockstep, GL, sweep |
| A6 | **Preload equivalence (BMC and sweep only).** The formal/sweep builds replace `md2_cfg_bank` by a constant equal to what the image writes (after `rst_q` release) and `md2_host` by a write sequencer that issues the image's non-configuration writes on the same internal bus; reads/SPI framing are not modelled. Latch write path and SPI framing have their own evidence (rows R4, R5). | rows F1-F3, S1 |
| A7 | **Lockstep stimulus.** Programs and configuration load through the real SPI pins at clk/16 in lockstep and GL rows; peer feedback for protocol benches uses the previous cycle's reference outputs. | lockstep, campaign |

## 3. Claim to evidence table

### 3.1 Function of the v2 machine (r4b / v2 tree)

| ID | Claim | Kind | Files and revision | Assumptions and limits |
|---|---|---|---|---|
| R1 | v2 RTL equals the v2 cycle model on every pin every cycle for 9 directed scenarios (smoke, eth_loopback, follower, hold, taps, units, reset_mid, spi_target, shifter_parallel) and seeded random scenarios | lockstep RTL | `code/tests/lockstep_v2/` ; `data/raw/v2_resume_sol_20261112/` ; r4b numbers in `BOTS/PLANS/STATUS.md` (2026-11-13 handoff: GL 25/25 incl. 16 random seeds) ; v3-tree run `data/raw/v3_rtl_20261116/lockstep_full.log` (18 passed, includes all v2 scenarios unchanged) | A1, A5, A7. Agreement on tested cases only |
| R2 | Seven RTL mutants (start commit, FIRST, bit order, hold, round-robin, write-group order, stale-landing) are detected by lockstep | lockstep RTL (mutation) | `code/tests/lockstep_v2/README.md` section "Mutation checks" | three mutants originally survived until `spi_target` was added |
| R3 | Unit contracts of the **v1** units (beat generator, write groups, move bus, pointers/arbiter, engine, LFSR, accumulator, round-robin core) | proved (k-induction), 9 planted mutants rejected | `code/tests/formal/*.sby`, `wiki/VERIFICATION.md` section 3 | **v1 RTL only** (`src/md_*.v` no longer exist; the v2 units `md2_*` are not covered by these proofs). Do not cite for v2 |
| R4 | Latch write path with back-annotated delays: every latch takes exactly what the host wrote, no setup/hold/width violation | SDF (skeleton run r4) | `BOTS/PLANS/DECISIONS.md` D24 addendum ; `data/raw/v2pnr_skeleton_20261112/` | A3, A4; skeleton netlist, full-v2 SDF rerun is in R6 |
| R5 | Host SPI link framing and register read-back | lockstep RTL | every lockstep scenario loads and reads through the SPI pins | not formally proved (`wiki/VERIFICATION.md` section 3 "Not covered formally") |
| R6 | r4b routed netlist equals the model: GL 1/1 (TT template), full GL 25/25, SDF typ/slow/fast 13/13 each | gate-level, SDF | `BOTS/PLANS/STATUS.md` 2026-11-13 handoff ; `data/raw/r4b_only_20261113T1438/` | A4, A5. Covers r4b RTL only |
| R7 | Compiled protocols on the chip: UART, SPI 0-3, I2C 100/400 kHz, USB-LS, Ethernet 10M, JTAG, SWD, PS/2, CAN, HDLC, diff-Manchester; each independently decoded, corrupted-pin control rejected | RTL, gate-level, SDF (75/75 + 13/13) | `data/processed/v2_protocol_campaign_20261115/report.md` ; raw `data/raw/v2_protocols_20261115T1942/` ; `code/tests/protocol_campaign/` | these are transmit waveform demonstrations for most families (no target/arbiter engines, USB no enumeration, Ethernet no full MAC); A1, A4 |
| R8 | Score compiler output on RTL, routed gates and SDF: 20 distinct cases, 105/105 runs; speed points UART TX 10 Mbaud, RX 3 Mbaud, SPI 8.57 MHz, I2C ctrl 3.75 MHz (stress), Ethernet 10M | RTL, gate-level, SDF; rate points on model | `data/processed/score_speed_20261116/report.md` ; `data/raw/score_speed_20261115T2045/` ; `code/tests/score_rtl/`, `code/tests/score_speed/` | 460/460 software tests; highest tested pass is not a proven maximum; qualified on r4b netlist only |
| R9 | STA r4b at 16.667 ns: setup +5.584 (typ) / +2.284 (slow) / +6.328 (fast) ns; hold +0.279 / +0.588 / +0.100 ns; slew and cap violations 0 | STA | `data/processed/v2_protocol_campaign_20261115/report.md` ; STATUS.md 2026-11-13 and 2026-11-15 handoffs ; `code/flow/runpod/protocol_openroad.py` | A2; r4b netlist, not v3 |
| R10 | r4b: route DRC 0, antenna 0, LVS 0, TT precheck passed 2026-11-13 12:42 UTC | physical (DRC/LVS/precheck) | STATUS.md 2026-11-13 handoff ; `data/raw/r4b_only_20261113T1438/` | r4b only; IR drop estimates are typical-activity estimates |

### 3.2 Verification added in v3 (Track D)

Raw logs and traces are in `data/raw/v3_verif_20261116/`. All ran on the frozen baseline snapshot (v2 RTL plus the
compiler as of 2026-11-16 working tree), Windows 11, OSS CAD Suite 2026-10-22 (Yosys 0.70+190, SymbiYosys with
yosys-slang and bitwuzla, Icarus 14.0 devel), Python 3.12. The harnesses take the source root as a parameter so they
re-run unchanged on the v3 tree.

| ID | Claim | Kind | Files | Assumptions and limits |
|---|---|---|---|---|
| F1 | **Compiled UART transmitter (uart_8n1 sender, tx=O8, 10 Mbaud = 6 clk/bit), full-chip RTL:** for every payload byte p (256 values) and every extra HOSTIN delay d in 0..11 except d = 2: O8 is high until the first low cycle t0; O8(t0+k) equals the reference frame {0, p[0..7] LSB first, 1} at 6 clk per bit for k in 0..59; O8 is high from t0+60; t0 is within 24 cycles of the HOSTIN write; line-0 phase is 1 at t0 (edge on the beat grid). | bounded-proved (BMC) | `code/tests/formal_programs/` (`fv_uart_tx.sv`, `gen_fv.py`, `run_proofs.py`, `rtl_fv/`); results `data/raw/v3_verif_20261116/` | **PASS**, depth 200 (BMC covers steps 0..199), 13 min 31 s on one core (`bmc_uart_tx/p_safe/`; the longest frame ends at about step 190). Non-vacuity: the cover task `fell && off == 62` (a complete frame) is reached at step 174 (`bmc_uart_tx/p_cover/`, depth 175, 7 min 31 s), so the proved depth contains complete frames. A5 stronger (no zero memory), A6, input pins unconstrained (free every cycle), reset released at cycle 3, a single HOSTIN write, d in 0..11 after an 18-cycle settle gap (idle loop period 12) |
| F2 | **The same property without the d != 2 exclusion fails** with a counterexample: the HOSTIN-drop hazard (below). | BMC counterexample | `bmc_uart_tx/p_hazard/`: **FAIL** at step 133 (P4, frame never started), counterexample payload 0x8b, delay 2, as predicted by the model and RTL simulation | the exclusion `d != 2` is the documented hazard, not a proof gap |
| F3 | **Mutation teeth:** four mutants each fail the proof: two compiled from a mutated score (stop bit low, start bit high) and two patches of the compiled host writes (beat MOD 7 instead of 6, output LUT stop symbol low); two score mutants (msb first, data:u7) are rejected statically by the compiler's own E-TIME check at 10 Mbaud and so never reach the chip | BMC counterexamples | `bmc_uart_tx/p_mut_*/`: `stop_bit_low` (score mutant) fails at step 166 (frame check), `start_bit_high` (score mutant) at 124, image `img_mod7` at 122, image `img_stop_low` at 118; each with a concrete payload and delay in its `trace.vcd` | the mutant list is small and chosen by hand |
| F4 | Input-reacting program (UART receive, symbolic byte and start offset) | **not done** | BMC depth would be about 350 steps (3 Mbaud = 20 clk/bit, ten bits, load and settle); step cost observed 3 to 6 s at depth 120 to 140 with six jobs in parallel, so well over the 20-minute bound | recorded as infeasible within the bound; reducing it by shrinking the frame would not be the same program |
| S1 | **Single-instruction sweep, RTL vs model, state compared every cycle** (pins, ACC/R0-3, flags, shifters, counters, LFSRs, pointer, stream positions, thread and line state, mailbox, conflict/hazard): every (guard, source, destination) in each of the 3 move slots (3 x 16,128 = 48,384 words; destination T.STOP excluded and swept separately), all 4 guards x 64 sources x 64 cond values with destination ACC.LD (16,384 words), and T.STOP with 4 guards x 64 sources (256 words, 6 threads per batch) | exhaustive on RTL and model for these sets | `code/tests/isa_sweep/` (`sweep.py`, `skeleton.mas`); counts in `data/raw/v3_verif_20261116/isa_sweep_results.json` | encoding space: 2^64 words, 2^14 per move, so it is **not** exhaustive over the word; cross-slot interaction is sampled only. 0 mismatching rows. A5, A6; one thread, 4 cycles per instruction, state evolves across words |
| S2 | Random sample: 12,000 seeded random 64-bit words (T.STOP replaced), jumps and pause included | sample, RTL vs model | same | **824 of 12,000 words executed** (random jumps loop early), so cross-slot coverage is weak; do not read as 12,000 encodings tested |
| S3 | The sweep has teeth: a planted ACC.SUB carry mutant (`>=` to `>`) is caught (118 mismatching rows in 3 batches) | RTL mutation | `data/raw/v3_verif_20261116/isa_mutant_check.txt` | one mutant only |
| C1 | **CDC:** on the r4b post-route netlist every asynchronous input bit (`ui_in[7:0]`, `uio_in[7:0]`) reaches only a stage-1 flop, whose output feeds only a stage-2 flop, both clocked by `clk`; `rst_n` reaches only reset pins of a two-flop release chain (tie-high D); `ena` unused; 0 exceptions, 32 waivers | structural (netlist) | `code/flow/cdc/cdc_check.py`, `test_cdc_check.py` (5 tests); report `data/raw/v3_verif_20261116/cdc_r4b.txt`/`.json`; netlist from the r4b archive `final/nl/tt_um_brentius_metronome.nl.v` | the 32 waivers are the synchronous-reset ANDs (`raw & rst_q` before stage 1 and `s1 & rst_q` before stage 2) that synthesis built; waived because the other input is a flop output. Structural only: no metastability or timing claim. r4b netlist, not v3 |
| L1 | **Host-loader contract:** the loader reads line CTL, thread STAT and CTRL.RUN before every write and refuses writes that would pass a field through mixed values or race a fetch (rules C1-C8) | model (host software against the cycle model) | `code/host2/metronome2_tools/loader_contract.py`; `code/host2/tests/test_loader_contract.py` (19 pass); host2 suite 86 pass | protects only writes issued through it; no RTL change (double buffering rejected for area); model-side flag is Track A's (SPEC_V2 12.5) |

**Finding F-HOSTIN (fixed by Track C; historical repro preserved):** `data/raw/v3_verif_20261116/hostin_drop_repro.md`. The earlier compiled UART sender's
idle loop samples HOST.INV twice per two beats; a HOSTIN write landing between the samples consumes the byte and sends it
with no start bit. Model and RTL agreed; 1 write phase in12 at10Mbaud. The compiler idle loop now samples once, with phase-sweep coverage. Final v3 BMC passes without F1's exclusion; the historical baseline counterexample remains valid for its original image.

### 3.3 v3 RTL bundle (Track A; SPEC_V2 section 12)

| ID | Claim | Kind | Files | Limits |
|---|---|---|---|---|
| V1 | All v2 lockstep scenarios unchanged plus v3 directed and random3 scenarios: 18 passed | lockstep RTL | `data/raw/v3_rtl_20261116/lockstep_full.log`, `code/tests/lockstep_v2/` | A1, A5, A7; RTL vs model only |
| V2 | Freeze/capture properties on `md2_stream` (CAP=1) and `md2_mem`: k-induction proof and cover, 4 planted mutants rejected (6 tests) | proved (unit level) | `data/raw/v3_rtl_20261116/formal_v3_freeze.log`, `code/tests/formal/test_v3_formal.py`, `fv_v3_freeze.sv`, `v3_freeze.sby` | two units only |
| V3 | v3 mutation checks: 6 of 6 RTL mutants killed after adding a burst case (one survived the first two runs) | lockstep RTL (mutation) | `data/raw/v3_rtl_20261116/mutate_v3_run{1,2,3}_*.log` | survivors recorded, not hidden |
| V4 | v3 adds +12,021 um2 synthesized (292,047.6 vs 280,026.4 baseline), 1,004 to 1,096 flops, 2,084 to 2,112 latches | synthesized estimate | `sim/numerics/v3_area/AREA_V3.md`, `data/raw/v3_rtl_20261116/area_v3.log` | typical library, pre-placement; says nothing about fit or 60 MHz |
| V5 | v3 model and block tests, lint | model, RTL lint | `data/raw/v3_rtl_20261116/model_tests.log`, `rtl_v2.log` | |
| V6 | v3 routed netlist, three-corner setup/hold, full precheck/DRC and LVS; TTGL1, GL25, SDF39, Score80, protocol60 cases pass | gate-level, SDF, STA, physical/precheck | `data/processed/v3/physical_r1_20261116/report.md`; raw `data/raw/v3_final_20261116T2205/`, archive and native states |16.667ns, IHP8x4; A3-A5 and documented SDF limits; software HDLC G6 xfail remains; no silicon result |

### 3.4 Listener, autobaud, library and score tooling (Tracks B and C, plus earlier software)

All rows are model only: the v2 cycle model plus independent decoders, with no RTL, gate-level, STA or hardware run
behind them.

| ID | Claim | Kind | Files | Limits |
|---|---|---|---|---|
| T1 | Listener projection (input-only role) logs per-frame status and timestamps for UART, Ethernet receive and SPI | model | `code/scorec/scorec/listener.py`, `spi_listener.py`; `code/tests/scorec/test_listener.py` | no RTL/GL/STA; one-wire/arbitration-loss scope as documented in the module |
| T2 | Autobaud, plan B (chip measures, host sets the divider) | model | `code/scorec/scorec/autobaud.py`; `code/tests/scorec/test_autobaud.py` | plan A impossible: config is write-only latch state |
| T3 | Protocol library (WS2812, DMX512, Wiegand, HDLC, 1-Wire, SWD, JTAG, MDIO, SPI/I2C targets, pattern generator, logic analyser) with a does / does-not table | model (compiled) or codec level, per row | `wiki/PROTOCOL_LIBRARY.md`, `code/score/lib/`, `code/tests/score_lib/` | each row states which of the two kinds it is; HDLC compiled sender ignores stuffing (gap C2) |
| T4 | Score stress, mutation, duet, sweep, coding and transcription tools | model | `code/tests/scorec/test_{stress,mutation,duet,sweep,coding}.py`, `code/tests/transcribe/` | software evidence |
| T5 | Score language, codec and compiler: 460/460 software tests at 2026-11-16 | model | `data/processed/score_speed_20261116/report.md` | |

### 3.5 Hardware

None. No silicon, FPGA prototype or RP2350 board measurement exists for any row.

## 4. Mapping to the judging criteria

Source of criteria: `AGENTS.md` (the blog page, https://blog.janestreet.com/protocol-emulator-asic-competition/, could not
be re-fetched in this session; the FAQ may change, so re-read it before submission).

| Criterion | Evidence in the repository |
|---|---|
| **Flexibility: reprogrammable for protocols it was not designed for** | one machine, many protocols from a score: campaign R7 (11 families, two custom), library T3, compiler R8, listener/autobaud T1/T2, live-pin tables and debug v3 (SPEC_V2 section 12); no fixed UART/SPI/I2C block exists (`wiki/ARCHITECTURE.md`, `wiki/SPEC_V2.md`). A protocol not in the library is shown by the custom HDLC and diff-Manchester cases and by `code/score/examples/` |
| **Novelty** | beat-grid machine with rational divider, hold/stretch and threads over shared units (`wiki/SPEC_V2.md`); one score projected as controller, target and listener (`wiki/SPEC_V2_SCORE.md`); host-side transcription and stress projections (`code/tests/transcribe`, `test_stress.py`); the execution digest and debug freeze (SPEC_V2 section 12) |
| **Verification approach** | independence structure and lockstep (`wiki/VERIFICATION.md` sections 1-2); unit proofs (v1) and v3 freeze proofs (R3, V2); bounded proof of a compiled program (F1-F3); exhaustive single-instruction sweep (S1); mutation at three levels (R2, V3, F3, S3, `test_mutation.py`); CDC check (C1); loader contract (L1); gate-level and SDF on the routed netlist (R6-R8); STA (R9). This page is the acceptance report that keeps the kinds apart |
| **Write-up quality** | `wiki/` (ARCHITECTURE, SPEC_V2, SPEC_V2_SCORE, TOOLCHAIN_V2, VERIFICATION, PROTOCOL_LIBRARY, this file), the does/does-not table, the findings with repros (`data/raw/v3_verif_20261116/hostin_drop_repro.md`), and decision records `BOTS/PLANS/DECISIONS.md` (local, ignored by git) |
| **Physical constraints (IHP 130 nm, 8x4 tiles, 24 pins, 60 MHz)** | r4b: R9,R10; v3: V6 physical/precheck/STA at16.667ns, unchanged pin map; real board clock remains unmeasured |

## 5. What is not claimed

- Silicon, FPGA or RP2350 behaviour; the 60 MHz clock as delivered by the board.
- Complete silicon timing/functionality from the limited physical, GL, SDF and STA evidence in V6.
- Complete formal verification of the v2 RTL: R3 is v1 units; the v2 units are covered by lockstep, the sweep and the
  compiled-program BMC for named programs only.
- Unknown-memory start-up in lockstep, GL and sweep (A5).
- Receive-side compiled-program proof (F4).
- That every compiled sender is free of the HOSTIN hazard; only UART TX at 10 Mbaud is characterised.
