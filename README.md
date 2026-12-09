# Metronome v5.0: a reprogrammable protocol emulator ASIC

Metronome is an entry for Jane Street's [protocol emulator ASIC competition](https://blog.janestreet.com/protocol-emulator-asic-competition/).
It targets IHP 130 nm CMOS5L through Tiny Tapeout: 8x4 tiles (about 1 mm²), 24 digital pins plus clock and reset, and the
60 MHz clock from the demo board's RP2350.

The die has no UART, SPI, I2C, USB or CAN block. A protocol is a **program image** that the host loads over SPI. The image
holds timing parameters, pin lookup tables, line-coding transition tables, stream buffers and a few hundred words of core
code. The same silicon becomes a USB full-speed transmitter, a CAN 2.0A node, an NEC infrared remote, an OpenOCD-visible
JTAG TAP or a UART learner, depending only on what is written into it.

## The machine in one paragraph

Four **lines** are programmable beat generators. Each line has a rational phase divider (`INC`/`MOD`), three sample taps,
an edge follower with a capture window, hold (clock stretching) and 32-entry input-symbol lookup tables. Lines decide
*when* a pin is sampled or changed. Two **cores** run six event-triggered **threads**. Each core has a 256 x 64-bit
program memory and three move slots per instruction, and the cores decide *what* is sent or acted on. Two **streams** move
bytes between the shared SRAM data memory and the lines. Fourteen output pins are driven through per-pin lookup tables
indexed by line symbols, so pin polarity, tristate and multi-wire encodings are table contents. The cycle-exact
behaviour is specified in [wiki/SPEC_V2.md](wiki/SPEC_V2.md), with the generated register and ISA tables in
[wiki/ISA_TABLES_V2.md](wiki/ISA_TABLES_V2.md).

## What v5.0 adds

v5.0 lets a line serialise or deserialise a stream with **no core instruction per bit**. A small loadable state machine
then applies line coding (NRZI, bit stuffing, biphase) to the bit sequence. These codings are table contents, not fixed
blocks. Every new configuration bit and flop resets to 0, and with all v5 bits at 0 the machine is v4, cycle for cycle
([SPEC_V2 §14](wiki/SPEC_V2.md#14-v5-additions-draft-2026-12-08-branch-metronome-v50)).

| Feature | Register | What it does |
|---|---|---|
| `TMMASK` | `LINE.T0EDGE[7]` | Suppresses the line's `TAPMISS` event, for follower lines whose edge-driven beats legitimately arrive before a tap. |
| Second modulus | `LINE.MOD2` (16 bits), `LINE.V5[1:0]` `MOD2_SEL` | While a selected `COMMITTED` bit is 1, the beat generator uses `MOD2` instead of `MOD`. This gives per-symbol bit lengths, such as NEC IR space lengths or a USB SE0 end of packet, without core writes. |
| Direct stream TX/RX/duplex | `LINE.V5[4:2]` `SER_MODE`, `STR_SEL` | A TX line commits the bound stream's next bit at each beat and advances the stream in the same cycle. An RX line pushes each sampled symbol into a stream. Duplex binds TX and RX to opposite streams on one line. |
| Line-coding tables | `LCT0`, `LCT1` at `0x20E0`/`0x20F0`; `LINE.V5[7:5]` `LCT_EN`, `LCT_MODE` | Lines 0 and 1 each get a 16-entry table indexed `{state[2:0], d}`, an 8-state transition table. TX entries choose the next line level, symbol bit 1 and a *hold* (emit without consuming). RX entries drop, push decoded or raw bits, or flag an error. One table format expresses USB NRZI with 6-ones stuffing, CAN chained 5-equal-bit stuffing, HDLC 5-ones stuffing and biphase-mark. |
| `LCTERR` | `LRT.STAT[1]` (write 1 to clear) | Sticky receive-side line-coding fault, such as seven ones on USB or six equal bits on CAN. It is kept out of `ERRSUM` and the IRQ, so v4 status semantics are unchanged. |

The configuration window, address decode width, `CTRL.ID` and every v4 address are unchanged. The LCT block fills
previously unused bytes inside the existing window. Configuration grows from 2,112 to 2,468 logical latch bits.

### Retained from v4 and earlier

- **Core-written configuration** (`CW.AL`/`CW.AH`/`CW.D`): firmware can re-time its own lines, the basis of the on-chip
  autobaud and the protocol learner.
- **Edge capture and replay** on stream S0 with a 1-cycle-resolution timestamp, plus freeze, single-step and debug readback.
- **Execution digest** (MISR) for checking a run's output over SPI.
- The **Score** language and compiler (`code/score`, `code/scorec`). One protocol description compiles to controller,
  target and listener programs.
- Flagship v4 firmware: a tri-protocol hub (UART RX, SPI controller and Manchester beacon from one image), an adversarial
  UART/Manchester auto-learner, and a 16-state JTAG TAP that unmodified OpenOCD discovers and drives.

## Quickstart for judges

The replay tool needs only Python 3.12 or later for the cycle model. Icarus Verilog, sigrok-cli and OpenOCD are optional
and only needed for the flags that use them.

```sh
python code/host2/judge_replay.py --list                           # demo registry: protocol, bit rate, mechanism, oracle
python code/host2/judge_replay.py --quick                          # every demo on the Python cycle model (the default)
python code/host2/judge_replay.py --demo usb_fs_12m --rtl --sigrok # full-chip Icarus RTL in lockstep, decoded by sigrok-cli
python code/host2/judge_replay.py --demo can_hw_1m --rtl           # CAN 2.0A, hardware stuffing and destuffing
python code/host2/judge_replay.py --demo jtag_tap --openocd        # unmodified OpenOCD drives the on-chip TAP
```

Other flags: `--json` (machine-readable output), `--out DIR` (keep VCDs, logs and `report.json`), `--jobs N` (model
worker processes). `--rtl` needs `--demo`. `--openocd` needs `--demo jtag_tap`. `--sigrok` (alias `--with-sigrok`)
applies to `usb_fs_12m`, `can_hw_1m` and `nec_ir_mod2`. The demos are `usb_fs_12m`, `can_hw_1m`, `nec_ir_mod2`,
`direct_30m`, `tri_protocol_hub`, `auto_learn` and `jtag_tap`. The exit status is 0 when everything passes, 1 when a
check fails and 2 for a usage error or a missing tool. Tools are looked up on `PATH`, or under `OSS_CAD_SUITE` for
`--rtl` and `--openocd`.

Option B (commit `7784a2f`) passed 7/7 demos with `--quick` on the cycle model. The scorecard prints the evidence class
of each run.

**Protocol Studio.** [docs/studio/index.html](docs/studio/index.html) is an offline, single-file page for exploring
the line-coding tables, captured RTL waveforms and the evidence list in a browser. Its data block is generated from the
repository and the local evidence folders by [export_studio_data.py](code/host2/export_studio_data.py).

## Evidence summary

Each claim names its evidence class. A passing RTL lockstep does not establish 60 MHz timing closure or silicon
behaviour. The full acceptance report, with revisions, tools and limits, is [wiki/EVIDENCE.md](wiki/EVIDENCE.md).

| Claim | Class | Status | Source |
|---|---|---|---|
| v5 features (TMMASK, MOD2, direct TX/RX/duplex, LCT TX/RX, LCTERR) in the cycle model | model | `code/tests/md2` and `test_judge_replay.py`: 106 passed, including 37 `test_v5_model.py` tests (6 v4-equivalence scenarios and 6 audit regressions). `judge_replay.py --quick` 7/7 | [test_v5_model.py](code/tests/md2/test_v5_model.py) |
| Option B full-chip v5 scenarios and audit counterexamples | RTL-simulated (Icarus) | `test_v5_features.py -k "not nec_nominal"` passed 32, deselected 2. The pin comparison covered 340,882 demo cycles and 57,562 audit cycles with 0 mismatches. All 9 wire-mutation negative controls were rejected | `data/raw/v5_optb_verify_20261208/`¹ |
| USB-FS 12 Mbit/s, CAN 2.0A 1 Mbit/s and NEC IR decoded from Option B RTL pin traces | external decoder (sigrok-cli) | 3/3 exit 0 (`usb_packet` DATA0, `can` ID 0x2A3, `ir_nec` address 0x59, command 0x16) | [Protocol Studio](docs/studio/index.html) |
| Option B lockstep, lint, power-up and CDC | RTL-simulated, lint, structural | `test_lockstep_v2.py` 27/27 (16 serial + 4+4+3 sharded). `mutate_v3.py` 11/11 killed. `xinit` 25/25. Verilator lint 3 passed, 0 `%Warning`. `test_cfg_split.py` + `test_cdc.py` 14 passed | `data/raw/v5_optb_verify_20261208/`¹ |
| v4 suites on Option B (`7784a2f`) | RTL-simulated and model | 421 passed, 0 failed, 1 skipped (slow Wiegand, passed separately), 1 xfailed (HDLC gap G6). 2,106,803 full-chip RTL cycles across 11 simulations, 0 mismatches | `data/processed/v5_optb_v4_regs_20261208/report.md`¹ |
| NEC IR at nominal 562.5 µs timing on Option B (`7784a2f`) | RTL-simulated (Icarus), external decoder (sigrok-cli) | 2 passed, 4,470,353 cycles each, 0 mismatches, 0 core instructions. `ir_nec` decoded 0x59/0xA6 and 0x16/0xE9 from the baseband transmit envelope (no 38 kHz carrier); shortened-space negative controls rejected | `data/processed/v5_nec_nominal_20261208/report.md`¹ |
| Hardcaml twin of `md2_line` (Linux CI `48204384955` on `7784a2f`) | RTL-simulated, formal (Yosys/EQY), CI | Passed in 4m53s (OCaml 5.2.1, Hardcaml v0.17.0, Dune 3.25.0): 25 Cyclesim + 4 Score DSL tests, 438 directed checks, Score checks pass, and newly emitted `md2_line_hc.v` proved **272/272** `$equiv` cells, **104/104** native EQY partitions (0 warnings), **8/8** mutants rejected (self 610/610 & 112/112 EQY, proxy 536/536 & 105/105 EQY, neg control rejected). `test` (`48204384925`) and `docs` (`48204385064`) also passed | `data/processed/hardcaml_20261207/report.md`¹, [local results](wiki/EVIDENCE.md#verified-on-metronome-v50), [workflow](.github/workflows/hardcaml.yaml) |
| Option B pin-level protocol behaviour (TMMASK, MOD2, LCT) | theorem proving (Lean 4, ASIClib-generated model) | 67 build jobs, exit 0, 3 bounded pin-level theorems, 0 `sorry`/`admit`, and byte-identical Python cross-checks. `asiclib rtl-equiv` ran and exited 0 with `SKIPPED (memories, 0.0 s)`. Model fidelity rests on the generator and Python cross-checks | [formal/asiclib_v5/](formal/asiclib_v5/README.md), [proof scope](wiki/EVIDENCE.md#lean-proofs-of-v5-pin-level-behaviour) |
| v5 synthesis replica on `8b6f491` | synthesized (local Yosys 0.70+190) | 359,574 µm², 26,382 cells, `check` 0 problems. 2,462 config latches, all `*.u_l`. 11 replicated `frz` flops, maximum fanout 57 (215 with 7 flops) | `data/processed/v5_gds_prep_20261207/report.md`¹ |
| v4 fallback (`v4.0-fallback-20261207`) physical closure | STA, precheck (LibreLane 3.1.0.dev4) | Slow-corner setup +1.463 ns at 16.667 ns, precheck passed, 214 routed simulation cases | [wiki/EVIDENCE.md](wiki/EVIDENCE.md#metronome-v4-qualification) |
| v5 place and route, interim (CI run `47983099250`, LibreLane 3.1.0.dev8) | CI: STA, physical | Run failed on slow-corner setup. IR drop 0.219 mV VPWR / 0.188 mV VGND worst, Netgen LVS clean, routing DRC 0, antenna 0, slew/cap 0, hold met, typical +4.221 ns and fast +5.637 ns setup met | [wiki/EVIDENCE.md](wiki/EVIDENCE.md#verified-on-metronome-v50) |
| v5 place and route, CI `48085480881` (`b48b735`, wire limit 0) | CI: STA, physical | **FAILED**. Slow-corner setup worst slack −1.229 ns, TNS −11.930 ns, 30 violations (12 MOD2 `fired`, 18 `g_s[0].u.pos[7]`). Max-slew violations 2,221 / 247 / 69 (slow/typ/fast) and 15 SRAM `A_DOUT` max-cap violations (0.074–0.112 pF, limit 0.064 pF). Netgen LVS clean, detailed routing 0 DRC in 10 iterations, IR drop 0.480 mV VPWR / 0.192 mV VGND, standard-cell area 488,395 µm² (51.84%) | `data/processed/v5_gds_prep_20261207/report.md`¹ §7 |
| Option B GDS, precheck and gate smoke (CI `48204384969` on `7784a2f`, LibreLane 3.1.0rc1, 150 µm wire limit) | CI: STA, physical, precheck, gate-level | `gds`, `precheck` (10/10, 0 SG13CMOS5L DRC items) and `gl_test` (`PASS=1`, 159,376.958 ns) **PASSED** (`viewer` failed HTTP 404, GitHub Pages disabled). At 16.667 ns (60 MHz): setup WS **+0.428118 / +4.698766 / +5.926480 ns** (slow/typ/fast), hold WS **+0.518833 / +0.225774 / +0.051899 ns**, 0 setup/hold/cap/fanout violations, all 12 MOD2 `fired` & 12 S0 `pos` positive, `{*u_l/D}` 2,462 latches. Stdcells 528,743 µm² (56.1244% stdcell / 65.7873% total util), 90,409 instances, DRT 0 DRC, 0 antenna, Netgen LVS clean, IR drop 0.41123 mV VPWR / 0.168218 mV VGND, typ power 9.795 mW. **Caveats:** **14 / 8 / 8** STA max-slew violations (`MAX_SLEW_VIOLATION_CORNERS=[""]`; 8 common on `u_dmem.u_sram/A_BM[31:24]` + 6 slow-only stdcells) and **226** Magic illegal-overlap reports (`ERROR_ON_ILLEGAL_OVERLAPS=false`) | `data/processed/v5_gds_prep_20261207/report.md`¹ §8, [wiki/EVIDENCE.md](wiki/EVIDENCE.md#option-b-routed-physical-checks) |
| Option B routed gate-level and 3-corner SDF simulation (`7784a2f` netlist) | gate-level, SDF (A4/A5 limits), sigrok-cli | **38/38** primary runs passed against `metronome2`, **0 mismatches across 1,058,427 cycles** (11/11 zero-delay = 312,321 cycles; 9/9 each typ/slow/fast = 248,702 cycles each; plus 3 byte-identical fresh-process USB-FS SDF cross-checks). sigrok decoded USB DATA0 `FF FF 00 05`, CAN `0x2A3` `00 78`, NEC `0x59/0xA6` `0x16/0xE9` (75× stretch). **A4/A5 limits:** omits SRAM timing (~6.5 ns slow) and cell-to-cell `INTERCONNECT` (84,015 arcs, max 0.098–0.104 ns), 4,076 unsupported `TIMINGCHECK` warnings/corner (0 other warnings/errors), zero-initialized SRAM | `data/processed/v5_gl_sdf_20261209/report.md`¹ |
| Option B post-route CDC and RTL-to-routed equivalence (`7784a2f` netlist) | structural CDC, formal (Yosys/EQY) | `cdc_check.py`: 16/16 synchronizers, 2 raw-reset sinks, 32 audited reset-gating waivers, 0 exceptions. SAT induction proved 34/34 reset/input-synchronizer bits and 4/4 EQY partitions passed (swapped-bit mutant caught). **Whole-chip RTL-to-routed equivalence is inconclusive** (300 s Yosys timeout, EQY stack overflow `0xC00000FD`) | `data/processed/v5_rtl_eq_netlist_20261209/report.md`¹ |
| Silicon and RP2350 board | hardware | **Pending**, none yet | |

¹ `data/` holds raw and processed evidence. It is Git-ignored, so these reports exist in the authoring checkout and are
not in a fresh clone.

## Repository map

| Path | Contents |
|---|---|
| [info.yaml](info.yaml), [src/](src/), [test/](test/), [docs/info.md](docs/info.md) | Tiny Tapeout submission view: RTL (`tt_um_brentius_metronome`), the template cocotb smoke test and the datasheet page |
| [wiki/](wiki/) | Specification ([SPEC_V2](wiki/SPEC_V2.md), [Score language](wiki/SPEC_V2_SCORE.md)), [ISA tables](wiki/ISA_TABLES_V2.md), [architecture](wiki/ARCHITECTURE.md), [verification](wiki/VERIFICATION.md), [evidence](wiki/EVIDENCE.md), [protocol library](wiki/PROTOCOL_LIBRARY.md) |
| [code/md2/](code/md2/) | Single source of truth for the machine tables (`machine.py`), generating `machine.json`, the Verilog maps and ISA_TABLES_V2 |
| [sim/reference/metronome2/](sim/reference/metronome2/) | Cycle-exact Python reference model (`Chip`) |
| [code/host2/](code/host2/) | Host toolchain: assembler and loader (`metronome2_tools`, including v5 table builders), transcription and learner firmware, examples, [judge_replay.py](code/host2/judge_replay.py) |
| [code/score/](code/score/), [code/scorec/](code/scorec/) | Score protocol language, library and compiler |
| [code/tests/](code/tests/) | Model, lockstep (`lockstep_v2`), sigrok, OpenOCD, formal, ISA sweep, CDC, Score and protocol campaign suites |
| [code/hardcaml/](code/hardcaml/) | Hardcaml (OCaml) twin of `md2_line` with a Yosys/EQY equivalence harness and a Score DSL |
| [lean/](lean/) | Lean 4 proofs of the v4 configuration write port and address decode |
| [formal/asiclib_v5/](formal/asiclib_v5/) | ASIClib-generated Lean model of the v5 chip and pin-level protocol theorems (TMMASK, MOD2, LCT) |
| [.github/workflows/](.github/workflows/) | Tiny Tapeout `gds`, `test`, `docs` and `fpga` flows, plus the `hardcaml` CI |

## Status and limits

Option B is committed at `7784a2f1d828ac9f0e740e230b5fe8f9f139b10d` on `metronome-v5.0`, above `b48b735` and the
frozen v4 fallback tag `v4.0-fallback-20261207` (`b73d84f`). Its source digests are below. `project.v` and
`md2_core.v` match `8b6f491`.

- `src/md2_line.v` `bac2b9e17706d1153aee2a171466fcb20fce2939316b933a718fc8d19bdcb243`
- `src/project.v` `7e8ecf799913ecb569636049ae916d817f584aac2e9d73c80cb7715c8573ef54`
- `src/md2_core.v` `8e221599c85a5d5dd0a0b9303acd17da0359defbd554236869ae2c4d50ec714b`
- `src/config.json` `ed7e5803b771018a040e7ac3c8dcc85275dc6b8917342322fb5c20e1fa4d1e44`

Option B removes `start_mod`. The line precomputes `tlt_m1` and `tlt_m2` against `c_mod` and `c_mod2` and selects
the result via `eff_m2` or `mod2_selected(comm_start)`. Yosys proved 578/578 (`HAS_LCT=0`) and 603/603
(`HAS_LCT=1`) cells for defined 2-state inputs, and rejected a negative control with 11 unproven cells. With an
unknown `MOD2_SEL` and both moduli above the taps, 4-state `tlt` can be `3'bxxx` on the baseline and `3'b111` on
Option B. `xinit` passed 25/25. `GRT_DESIGN_REPAIR_MAX_WIRE_LENGTH` is 150 µm.

In CI run `48204384969` on `7784a2f`, `gds`, `precheck` and `gl_test` passed (the separate `viewer` job failed HTTP 404
with GitHub Pages disabled). Extracted 60 MHz (`16.667 ns`) STA closed setup (+0.428118 ns slow, +4.698766 ns typ,
+5.926480 ns fast) and hold (+0.518833 ns slow, +0.225774 ns typ, +0.051899 ns fast) with 0 setup, hold, max-cap
and max-fanout violations; remaining physical caveats are 14/8/8 STA max-slew violations (checked with
`MAX_SLEW_VIOLATION_CORNERS=[""]`) and 226 Magic illegal-overlap reports (`ERROR_ON_ILLEGAL_OVERLAPS=false`). Routed
GL and 3-corner SDF simulation passed 38/38 primary runs (1,058,427 cycles, 0 mismatches) under A4/A5 Icarus SDF limits;
whole-chip RTL-to-routed-netlist formal equivalence remains inconclusive (34/34 synchronizer/reset bits and 4/4 EQY
partitions proved, full mapped Yosys run timed out at 300 s and EQY hit a Windows stack overflow `0xC00000FD`); and
fabricated silicon/RP2350 measurements remain pending. Submission deadline is 2027-01-18.
