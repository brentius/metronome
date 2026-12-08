# Evidence acceptance report

## Metronome v5.0 evidence

Status 2026-12-08. Branch `metronome-v5.0`, uncommitted working tree over tag `v4.0-fallback-20261207` (commit
`b73d84f`). The v5 register and semantic delta is normative in [SPEC_V2 §14](SPEC_V2.md#14-v5-additions-draft-2026-12-08-branch-metronome-v50).
The evidence kinds are those of section 1 below, and no kind stands in for another. `data/` is Git-ignored, so the
reports linked here exist in the authoring checkout and are not in a fresh clone.

**RTL revision.** The final v5 RTL includes the Prototype B freeze-flop split in `src/md2_core.v` and
`src/project.v`. SHA-256:

- `src/project.v` `7e8ecf799913ecb569636049ae916d817f584aac2e9d73c80cb7715c8573ef54`
- `src/md2_core.v` `8e221599c85a5d5dd0a0b9303acd17da0359defbd554236869ae2c4d50ec714b`

The rows below ran on this RTL unless a row says **pre-Prototype-B**. A pre-Prototype-B result was obtained on the
earlier v5 tree recorded in `data/raw/v5_demos_20261207/rtl/test_logs/git_head.txt` and has not been re-run on the
final RTL.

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

Final-RTL results are recorded in `data/processed/v5_demos_20261207/report.md` §3 and
`data/processed/v5_gds_prep_20261207/report.md` ("Prototype B applied to `src/`"), run 2026-12-08 on Windows 11.

| Evidence | Kind | Result | Source and limits |
|---|---|---|---|
| Model and replay-tool tests | model | `pytest code/tests/md2 code/host2/tests/test_judge_replay.py -q`: **106 passed** (182.0 s). These include the 37 `test_v5_model.py` tests (6 v4-equivalence scenarios and 6 audit regressions among them) and 15 replay-tool tests. `python code/host2/judge_replay.py --quick`: **7/7 demos passed** (46.2 s) | GDS-prep report. Model and host checks, not RTL. The v5 plan also records a 39-scenario v5 against v4 model comparison (2,170,945 cycles, identical), but that run used a scratch script and is not archived |
| 12 v5 scenarios, full-chip lockstep | RTL-simulated (Icarus 14.0 devel, IHP behavioural SRAM) | `pytest code/tests/lockstep_v2/test_v5_features.py -k "not nec_nominal"`: **32 passed, 2 deselected** (12 model, 12 RTL lockstep, 4 audit-model and 4 RTL-audit cases). The 12 RTL scenarios compared **340,882** cycles on `uo_out`, `uio_out` and `uio_oe` every cycle, with **0 mismatches**. They cover TMMASK 0 and 1, NEC IR on MOD2 + LCT, direct TX→pad→RX at 15 and 30 Mbit/s, duplex, USB-FS, USB-FS bad, CAN, CAN bad, HDLC and BMC. **9/9** wire-mutation negative controls (across 8 scenarios) were rejected. Wherever instructions were counted, 0 core instructions ran during the payload. USB-FS used 2 instructions in total, both outside the payload, for the EOP | Demo report §1 and §3; raw `data/raw/v5_demos_20261207/rtl/`. Instruction counts come from the model trace, not from inside the RTL. The nominal-timing NEC RTL case (`nec_nominal`, 4,470,353 cycles) was not run |
| Audit counterexamples, full-chip lockstep | RTL-simulated | 4 scenarios (`cfg_pipe_host_start_race`, `mod2_zero_wrap_65536`, `frozen_follow_sc_clear`, `frozen_replay_rewind_nv_clear`), **57,562** cycles in total (13,525–15,029 each), 0 mismatches. Each reads the previously diverging state back over SPI | `data/raw/v5_demos_20261207/rtl/v5_audit_*_summary.json`; SPEC_V2 §14.7 |
| External protocol decoders on RTL pin traces | external oracle (sigrok-cli 0.8.0-git-f44dd91) | **3/3** decodes logged exit 0. `usb_signalling` + `usb_packet`: SYNC, PID DATA0, data `FF FF 00 05`, CRC16 0xFC3F, 5 stuff bits, EOP. `can` at 1 Mbit/s: identifier 0x2A3, DLC 2, data 0x00 0x78, CRC-15 0x5FEE, end of frame. `ir_nec`: address 0x59/0xA6, command 0x16/0xE9 | Demo report §1 and §3. The VCDs are written from the RTL pin trace. The NEC case runs 75x faster than nominal. ACK is NACK on CAN because no other node is present. There are no electrical timing checks |
| v2, v3 and v4 lockstep scenarios, freeze/v3 mutants | RTL-simulated and model | `test_lockstep_v2.py`: **27 passed** (1430.48 s). `mutate_v3.py`: **11/11 KILLED** (443 s, exit 0) | Demo report §3 (`test_lockstep_v2.py`); stale pre-split `frz` matches in `code/tests/lockstep_v2/mutate_v3.py` updated for the 11-flop split and `frz_ir` |
| Lint, configuration split and CDC tests | RTL lint, RTL-simulated, structural | Verilator `--lint-only -Wall` on default, `-DSIM` and `-DUSE_IHP_SRAM`: **3 passed**, 0 `%Warning`. `test_cfg_split.py` + `test_cdc.py`: **14 passed** | GDS-prep report |
| `xinit` flop inventory and power-up simulations | RTL-simulated and structural (Icarus + Yosys) | `pytest code/tests/xinit -v`: **25 passed** (275.51 s — `test_inventory` + 24 random-init/power-up/reset-pulse/X-check cases). 188 reset + 11 no-reset storage cells (all classified), 3,047 storage paths, 0 fallback paths | [inventory_flops.py](../code/tests/xinit/inventory_flops.py) updated for named generate blocks (`g_lct.*`); `inventory.json` and `storage_paths.json` regenerated on final v5 RTL |
| v4 regressions, **pre-Prototype-B** | RTL-simulated and model | OpenOCD JTAG: 3 passed, 235,260 RTL cycles, 0 mismatches, IDCODE 0x4D455401, and the negative script exits 1. scorec + score_lib: 365 passed, 1 skipped, 1 xfailed (both markers pre-existing). `fw_auto_learn`: 45 passed (model). v4 flagship demos: 5 passed, including the `flag_tri_hub` RTL lockstep (195,553 cycles, 0 mismatches) | Demo report §2. Run on the earlier v5 RTL and **not re-run on the final RTL**. This run overwrote the Git-ignored v4-RTL `flag_tri_hub` copies in `data/raw/demos_v4_hardened_20261207/` |
| Hardcaml twin of `md2_line`, v5 sync | RTL-simulated, formal (local Yosys 0.70+190, EQY v0.70-1, SBY/Yices) | The directed Icarus bench passed **438 checks** with `HAS_LCT=1` and with `HAS_LCT=0`, and the proxy replay passed the same 438. Harness self-check: Yosys 619/619 `$equiv` cells, EQY **111/111** partitions, **8/8** mutants rejected, and the TMMASK negative control failed as required. Handwritten v5 RTL against the hand-transcribed proxy: Yosys 545/545 cells, EQY **104/104** partitions, **8/8** mutants rejected. Score goldens: **3/3** | `data/processed/hardcaml_20261207/report.md` ("Metronome v5 sync"). Covers `src/md2_line.v` only, which Prototype B did not touch. The proxy is a hand transcription of the OCaml. Hardcaml compilation and the emitted Verilog are not yet checked (pending below) |
| Local synthesis replica of LibreLane 3.1.0.dev8 step 06, final RTL | synthesized (local Yosys 0.70+190, Liberty mapping, CI keep emulation) | **26,382 cells, 359,574.1632 µm²**, of which 62,999.5968 µm² (17.52%) is sequential. That is +865.8 µm² (+0.24%) over the 358,708.4 µm² 7-flop replica. `check` reports 0 problems. **2,462 physical `dlhrq_1` latches**, all named `*.u_l`, so the `{*u_l/D}` SDC exception covers 100% of them. This compares with 2,468 logical configuration bits: the 6 missing latches are `LINE.V5[7:5]` (`LCT_EN`, `LCT_MODE`) on lines 2 and 3, which the RTL ignores (`HAS_LCT = l < 2`), so lines 0/1 have 250 latches each and lines 2/3 have 247 | GDS-prep report; raw `data/raw/v5_yosys_replica_20261208/v5_11frz_final/`. Not a CI, placed or timed result. The v4 calibration of this replica showed −1.1% cell drift from ABC version differences |
| Replicated `frz` tree, final RTL | synthesized (same replica) | All **11** replicated freeze flops survive with distinct outputs. Q fanout: `c0` 47, `c1` 50, `th` 51, `units` 49, `ctl` 19, `mem` 57 (maximum), `out` 15, lines 0..3 5/4/7/3. The largest replica fanout was 215 with the 7-flop split. `frzd`, a separate flat flop and not a replica, has fanout 67 | `v5_11frz_final/frz_fanout.txt`; GDS-prep report §5 for the 7-flop figure. Fanout counts are pre-placement and do not show timing closure |
| SRAM power-grid view transform | calculated against the local PDK LEFs, checked against the LibreLane 3.1.0.dev8 source | The plugin opens all 64 (256x64) and 32 (512x32) shared `VDD!`/`VDDARRAY!` columns, and leaves 0 Metal4 `OBS` inside any corridor. Pinned LEF digests match | GDS-prep report §1. The GDS digest half was not exercised locally, and nothing has run in CI yet |

### Pending for Metronome v5.0

| Item | What would settle it |
|---|---|
| Public `gds.yaml` run (OpenROAD through LibreLane 3.1.0.dev8) | `IRDropReport` passes VPWR **and** VGND with the SRAM power-grid view plugin, post-route slow-corner setup closes at 16.667 ns (60 MHz) and precheck DRC/LVS passes. The 11-flop `frz` split has local synthesis evidence only |
| Gate-level simulation of the v5 netlist | Tiny Tapeout GL smoke test, then the v5 lockstep scenarios on the routed netlist |
| Hardcaml Linux CI ([workflow](../.github/workflows/hardcaml.yaml)) | Dune build, Cyclesim and Score DSL tests, Verilog emission and Yosys/EQY on the emitted `md2_line_hc.v`. OCaml was unavailable on the Windows authoring machine |
| ASIClib and Lean formalization of v5 | Regenerate the Lean model and tables (`CONFIG_BITS_TOTAL` 2,468) from the final v5 RTL. Redo EQY alias matching for the renamed configuration cells |
| v4 regressions on the final RTL | Re-run OpenOCD, scorec + score_lib, `fw_auto_learn` and the v4 flagship demos (`flag_tri_hub`) |
| `nec_nominal` RTL case | Run the nominal-timing NEC lockstep (`V5_NEC_NOMINAL=1`) |
| Silicon and RP2350 board bring-up | Measurements on hardware. **None exist** for any version |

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
| Hardcaml twin of `md2_line` & `.score` DSL | authored / statically audited OCaml; local Yosys/EQY harness + RTL & codec checks | Local checks passed: Yosys self-equiv (495 `$equiv` cells), EQY (80/80 partitions), hand-transcribed proxy equiv (443 `$equiv` cells, 73/73 partitions), 6/6 injected-bug rejections + EQY negative control, 226 Icarus checks on gold RTL, 3/3 golden `.score` outputs match `code/score/lib`. | [code/hardcaml/](../code/hardcaml/), [hardcaml report](../data/processed/hardcaml_20261207/report.md), [CI workflow](../.github/workflows/hardcaml.yaml). **OCaml compilation, `Cyclesim`, and `md2_line_hc.v ≡ src/md2_line.v` are pending Linux CI** (no OCaml/opam/WSL/Docker on host). |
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
| A4 | **SDF limits.** SRAM and interconnect not annotated, TIMINGCHECKs not enforced in Icarus, pins sampled 8 ns after the edge; supplemental, not signoff. | all SDF rows |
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
