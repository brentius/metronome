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

On 2026-12-08 (Windows 11, Python 3.12.10, uncommitted final v5 tree over `b73d84f`), `--quick` passed 7/7 demos in
46.2 s. That run is cycle-model evidence only. The scorecard prints the evidence class of each run.

**Protocol Studio.** [docs/studio/index.html](docs/studio/index.html) is an offline, single-file page for exploring
the line-coding tables, captured RTL waveforms and the evidence list in a browser. Its data block is generated from the
repository and the local evidence folders by [export_studio_data.py](code/host2/export_studio_data.py).

## Evidence summary

Each claim names its evidence class. A passing RTL lockstep does not establish 60 MHz timing closure or silicon
behaviour. The full acceptance report, with revisions, tools and limits, is [wiki/EVIDENCE.md](wiki/EVIDENCE.md).

| Claim | Class | Status | Source |
|---|---|---|---|
| v5 features (TMMASK, MOD2, direct TX/RX/duplex, LCT TX/RX, LCTERR) in the cycle model | model | `code/tests/md2` and `test_judge_replay.py`: 106 passed, including 37 `test_v5_model.py` tests (6 v4-equivalence scenarios and 6 audit regressions). `judge_replay.py --quick` 7/7 | [test_v5_model.py](code/tests/md2/test_v5_model.py) |
| 12 v5 scenarios and 4 audit counterexamples on the final full-chip RTL against the model | RTL-simulated (Icarus) | `test_v5_features.py` (without `nec_nominal`): 32 passed, 2 deselected. 340,882 demo cycles and 57,562 audit cycles compared on every output pin, 0 mismatches. 9/9 wire-mutation negative controls rejected | [test_v5_features.py](code/tests/lockstep_v2/test_v5_features.py), `data/processed/v5_demos_20261207/report.md`¹ §3 |
| USB-FS 12 Mbit/s, CAN 2.0A 1 Mbit/s and NEC IR decoded from final-RTL pin traces | external decoder (sigrok-cli) | 3/3 exit 0: `usb_packet` DATA0, `can` ID 0x2A3, `ir_nec` address 0x59, command 0x16 | same report¹ |
| Final-RTL regression, lint and CDC | RTL-simulated, lint, structural | `test_lockstep_v2.py` 27 passed. `mutate_v3.py` 11/11 freeze/v3 mutants killed. `code/tests/xinit` 25 passed (`3,047` storage paths, `0` fallback). Verilator lint 3 passed with 0 `%Warning`. `test_cfg_split.py` + `test_cdc.py` 14 passed | `data/processed/v5_gds_prep_20261207/report.md`¹ |
| v4 suites on the v5 RTL (OpenOCD JTAG, scorec/score_lib, `fw_auto_learn`, `flag_tri_hub`) | RTL-simulated and model, **pre-Prototype-B v5 RTL** | Passed: OpenOCD 3/3 (235,260 RTL cycles), scorec + score_lib 365 passed (1 skipped, 1 xfailed), `flag_tri_hub` 195,553 RTL cycles with 0 mismatches. Not re-run on the final RTL | `data/processed/v5_demos_20261207/report.md`¹ §2 |
| Hardcaml twin of `md2_line` with v5 | RTL-simulated, formal (local Yosys/EQY) | 438 Icarus checks. EQY 111/111 (self) and 104/104 (proxy) partitions. 8/8 mutants rejected. 3/3 Score goldens | [code/hardcaml/](code/hardcaml/), `data/processed/hardcaml_20261207/report.md`¹ |
| v5 synthesis replica, final RTL | synthesized (local Yosys 0.70+190) | 359,574 µm², 26,382 cells, `check` 0 problems. 2,462 config latches, all `*.u_l`. 11 replicated `frz` flops, maximum fanout 57 (215 with 7 flops) | `data/processed/v5_gds_prep_20261207/report.md`¹ |
| v4 fallback (`v4.0-fallback-20261207`) physical closure | STA, precheck (LibreLane 3.1.0.dev4) | Slow-corner setup +1.463 ns at 16.667 ns, precheck passed, 214 routed simulation cases | [wiki/EVIDENCE.md](wiki/EVIDENCE.md#metronome-v4-qualification) |
| v5 PDN, GDS, 60 MHz STA, precheck, gate-level simulation | physical | **Pending** (public `gds.yaml` run, LibreLane 3.1.0.dev8) | [.github/workflows/gds.yaml](.github/workflows/gds.yaml) |
| Hardcaml compile, Cyclesim and emitted-Verilog equivalence | CI | **Pending** Linux CI on push | [.github/workflows/hardcaml.yaml](.github/workflows/hardcaml.yaml) |
| v5 formal proofs (ASIClib / Lean), `nec_nominal` on RTL | formal, RTL-simulated | **Pending** | [wiki/EVIDENCE.md](wiki/EVIDENCE.md#pending-for-metronome-v50) |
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
| [.github/workflows/](.github/workflows/) | Tiny Tapeout `gds`, `test`, `docs` and `fpga` flows, plus the `hardcaml` CI |

## Status and limits

v5.0 is on branch `metronome-v5.0`, over the frozen v4 fallback tag `v4.0-fallback-20261207` (`b73d84f`). The final v5
RTL has these SHA-256 digests:

- `src/project.v` `7e8ecf799913ecb569636049ae916d817f584aac2e9d73c80cb7715c8573ef54`
- `src/md2_core.v` `8e221599c85a5d5dd0a0b9303acd17da0359defbd554236869ae2c4d50ec714b`

It has RTL simulation and local synthesis evidence only. There is no v5 gate-level, routed-timing or precheck result
yet. Both `xinit` (`25 passed`, 3,047 storage paths, 0 fallback) and `mutate_v3.py` (`11/11 KILLED`) pass on the final RTL; only
the v4 regressions listed above (`openocd`, `scorec`/`score_lib`, `fw_auto_learn`, `flag_tri_hub`) predate the final freeze-flop split.

The v4 fallback closed at 60 MHz with LibreLane 3.1.0.dev4. A later LibreLane 3.1.0.dev8 CI run of the v4 sources failed
IR-drop connectivity (`PSM-0069`) and slow-corner setup (−2.016 ns; all 241 violating paths launch from the single `frz`
flop). v5 carries an SRAM power-grid view fix and an 11-flop `frz` tree aimed at these failures. Neither has passed a CI
run, and slow-corner closure is unverified. Nothing has been measured on silicon or on the RP2350 board. Submission
deadline: 2027-01-18.
