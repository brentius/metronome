<!---

This file is used to generate your project datasheet. Please fill in the information below and delete any unused
sections.

You can also include images in this folder and reference them in the markdown. Each image must be less than
512 kb in size, and the combined size of all images must be less than 1 MB.
-->

## How it works

Metronome v5.0 is a programmable protocol emulator. It contains no fixed UART, SPI, I2C, USB or CAN block. The host
loads a program image over SPI, and that image defines the protocol.

- **Four lines** are programmable beat generators. Each has a rational phase divider (`INC`/`MOD`), three sample taps,
  an edge follower with a capture window, hold (clock stretching) and lookup tables that turn sampled pins into input
  symbols. Lines schedule pin samples and output changes at programmable points within a bit period.
- **Two cores** run six event-triggered threads. Each core has 256 words of 64-bit program memory, and each word holds
  three moves. Threads react to beats, taps, pin edges, flags and host doorbells.
- **Two streams** move bytes between the on-chip SRAM data memory and the lines.
- **Fourteen outputs** (O0..O13) are driven through per-pin lookup tables indexed by line symbols. Eight of them also
  have a table-driven output enable.
- Sticky status flags report missed taps, late writes, write conflicts and stream starvation. They can raise `HOST_IRQ`.

v5.0 adds the following. With every v5 bit at 0 the chip behaves exactly as v4.

- `LINE.T0EDGE[7]` `TMMASK` suppresses a follower line's `TAPMISS` event.
- `LINE.MOD2` and `LINE.V5[1:0]` select a second bit period per symbol. Examples are NEC IR space lengths and a USB SE0
  end of packet.
- `LINE.V5[4:2]` connects a line directly to a stream: transmit, receive, or duplex on one pin. No core instruction runs
  per bit.
- `LCT0`/`LCT1` (lines 0 and 1) are 16-entry, 8-state line-coding tables. They encode USB NRZI with bit stuffing, CAN
  bit stuffing, HDLC bit stuffing and biphase-mark as loadable data.
- `LRT.STAT[1]` `LCTERR` flags a receive-side line-coding fault, such as a stuffing violation.

The cycle-exact specification is `wiki/SPEC_V2.md` (v5 delta in section 14). The register map is
`wiki/ISA_TABLES_V2.md`.

## How to test

### Clock, reset and host link

Supply a 60 MHz clock and pulse `rst_n` low before loading an image. The host link is an SPI target, mode 0, MSB first,
with SCK at or below clk/16 (3.75 MHz at 60 MHz).

| Pin | Name | Use |
|---|---|---|
| `ui[0]` | HOST_SCK | SPI clock from the host |
| `ui[1]` | HOST_CS_N | SPI chip select, active low |
| `ui[2]` | HOST_MOSI | SPI data to the chip |
| `ui[3..7]` | P8..P12 | Protocol inputs |
| `uo[0]` | HOST_MISO | SPI data from the chip |
| `uo[1]` | HOST_IRQ | Output-valid or error interrupt, enabled by `IRQEN` |
| `uo[2..7]` | O8..O13 | Protocol outputs |
| `uio[0..7]` | P0/O0..P7/O7 | Protocol inputs or outputs, direction set per pin by the loaded image |

Inputs pass through two-flop synchronisers. A transaction is a command byte (`0x02` write, `0x03` read), a 16-bit
address and then data bytes, with the address auto-incrementing. Apply the image's ordered writes, including the write
that enables execution. Configuration registers are write-only. After a power cycle or project reselection, reset and
reload the image.

### Replaying the demonstrations

From the repository root, with Python 3.12 or later:

```sh
python code/host2/judge_replay.py --list                           # the demo registry
python code/host2/judge_replay.py --quick                          # every demo on the cycle model
python code/host2/judge_replay.py --demo usb_fs_12m --rtl --sigrok # full-chip Icarus RTL, decoded by sigrok-cli
python code/host2/judge_replay.py --demo jtag_tap --openocd        # unmodified OpenOCD drives the on-chip TAP
```

The demos are `usb_fs_12m` (USB full speed, 12 Mbit/s), `can_hw_1m` (CAN 2.0A, 1 Mbit/s), `nec_ir_mod2` (NEC IR),
`direct_30m` (30 Mbit/s stream loopback), `tri_protocol_hub`, `auto_learn` and `jtag_tap`. Add `--json` for
machine-readable output and `--out DIR` to keep the VCDs and logs. Each run prints its evidence class: cycle model,
or full-chip RTL in lockstep with the model.

For the resident UART demonstration on a board, run `python -m transcribe demo-image resident-uart.json` from
`code/host2`. Load the image, send a 3.3 V UART signal to P5 (`uio[5]`) and capture the replay on O8 (`uo[2]`).
`code/host2/transcribe/README.md` gives the stimulus, SPI transactions and expected readback. This demonstration was
verified on the v4 design. All v5 bits default to 0.

### Verification status

The qualified v5.0 Option B revision is `7784a2f1d828ac9f0e740e230b5fe8f9f139b10d` on `metronome-v5.0` (over `b48b735`
and fallback tag `v4.0-fallback-20261207`). `md2_line.v` precomputes `tlt_m1` and `tlt_m2` against `c_mod` and
`c_mod2`, then selects via `eff_m2` or `mod2_selected(comm_start)`. `start_mod` is removed. SHA-256 digests are listed
in `wiki/EVIDENCE.md`.

- **Option B RTL simulation.** 12 v5 scenarios (340,882 cycles) and 4 audit cases (57,562 cycles) ran in full-chip
  Icarus lockstep against the Python reference model with 0 pin mismatches. sigrok-cli decoded USB-FS, CAN 2.0A and NEC
  IR from the RTL pin traces. The non-nominal feature suite passed 32 tests with 2 deselected. The v2 to v4 lockstep
  suite passed 27/27 (16 serial + 4+4+3 sharded). Configuration-split and CDC passed 14, Verilator lint passed 3 with
  0 `%Warning`, and `xinit` passed 25/25. The mutation suite killed 11/11 mutants. The model and replay-tool tests
  passed 106 and the quick replay passed 7/7.
- **Option B Yosys equivalence.** For defined 2-state inputs, Yosys proved 578/578 cells with `HAS_LCT=0` and
  603/603 with `HAS_LCT=1`, and rejected the negative control with 11 unproven cells. An unknown `MOD2_SEL` can yield
  4-state `tlt=3'bxxx` on the baseline and `tlt=3'b111` on Option B when both moduli exceed the taps.
- **v4 suites on Option B (`7784a2f`).** OpenOCD JTAG, Score compiler and library, auto-learner and flagship demos gave
  421 passed, 0 failed, 1 skipped (a slow Wiegand case, which passes when run separately) and 1 expected failure (an
  open HDLC stuffing gap). 2,106,803 full-chip RTL cycles across 11 simulations matched the model with 0 mismatches.
  The auto-learner suite itself is model only.
- **Nominal-timing NEC IR on Option B (`7784a2f`).** 4,470,353 cycles each on model and full-chip RTL with 0 mismatches
  and 0 core instructions, decoded by sigrok-cli (0x59/0xA6, 0x16/0xE9) from a baseband envelope without a 38 kHz carrier;
  shortened-space negative controls rejected.
- **Hardcaml line unit (Linux CI `48204384955` on `7784a2f`).** Passed in 4m53s (OCaml 5.2.1, Hardcaml v0.17.0, Dune
  3.25.0): 25 Cyclesim and 4 Score DSL tests, 438 directed Icarus checks, Score checks pass, and newly emitted
  `md2_line_hc.v` proved 272/272 `$equiv` cells, 104/104 native EQY partitions (0 warnings) and 8/8 mutants rejected
  (self 610/610 & 112/112 EQY, proxy 536/536 & 105/105 EQY, `ignore_tmmask` neg control caught). Tiny Tapeout `test`
  (`48204384925`) and `docs` (`48204385064`) also passed.
- **Option B Lean proofs.** The ASIClib model passed 67 build jobs and the TMMASK, MOD2 and line-coding pin-level checks
  with 0 `sorry`/`admit`. Phase 3A (8,267 cycles) and Phase 3B (36,100 cycles across 7 pins, 0 core instructions)
  matched the Python cross-checks byte for byte. `asiclib rtl-equiv` ran and exited 0 with `SKIPPED (memories, 0.0 s)`.
  ASIClib `2cc9169` skips designs with SRAM memories or clock gates. Model fidelity rests on the generator and Python
  cross-checks.
- **v5.0 CI place and route on `7784a2f` (`48204384969`, wire limit 150 µm).** Earlier runs `47983099250` and
  `48085480881` (wire limit 0) failed slow-corner setup (−1.236 ns and −1.229 ns). On `7784a2f`, `gds`, `precheck`
  (10/10 checks, 0 SG13CMOS5L DRC items) and `gl_test` (`PASS=1`, 159,376.958 ns) **passed**; the separate `viewer`
  job failed HTTP 404 because GitHub Pages is disabled. Extracted 60 MHz (`16.667 ns`) STA gave worst setup slack
  +0.428118 / +4.698766 / +5.926480 ns (slow/typ/fast) and worst hold slack +0.518833 / +0.225774 / +0.051899 ns,
  with 0 setup, hold, max-cap and max-fanout violations (all 12 MOD2 `fired` and 12 S0 `pos` endpoints positive;
  `{*u_l/D}` resolved to 2,462 latches). Detailed routing reached 0 DRC with 0 antenna violations; Netgen LVS matched
  uniquely; standard-cell area is 528,743 µm² (56.1244% stdcell / 65.7873% total util, 90,409 instances); static IR
  drop is 0.41123 mV VPWR / 0.168218 mV VGND; typical power is 9.795 mW. Physical caveats: STA logged 14 / 8 / 8
  max-slew violations (8 common on `u_dmem.u_sram/A_BM[31:24]` plus 6 slow-only stdcell pins; bypassed via
  `MAX_SLEW_VIOLATION_CORNERS=[""]`), and Magic SPICE extraction logged 226 illegal overlaps on SRAM LEF obstructions
  (`ERROR_ON_ILLEGAL_OVERLAPS=false`).
- **Routed gate-level and 3-corner SDF simulation (`7784a2f` netlist).** 38/38 primary runs passed against `metronome2`
  across zero-delay (11/11, 312,321 cycles) and `typ`/`slow`/`fast` SDF (9/9 each, 248,702 cycles each) — 1,058,427
  compared cycles total, 0 mismatches (plus 3 byte-identical fresh-process USB-FS cross-checks). `sigrok-cli` decoded
  USB DATA0 (`FF FF 00 05`), CAN (`0x2A3`, `00 78`) and NEC (`0x59/0xA6`, `0x16/0xE9` on 75× time-stretched VCD). A4/A5
  limits: omits SRAM timing (~6.5 ns slow) and cell-to-cell `INTERCONNECT` (84,015 arcs, max 0.098–0.104 ns), 4,076
  unsupported `TIMINGCHECK` warnings per corner (0 other warnings/errors), zero-initialized SRAM.
- **Post-route CDC and formal RTL-to-routed equivalence.** `cdc_check.py` verified 16/16 synchronizers, 2 raw-reset
  sinks, 32 audited synchronized-reset waivers and 0 exceptions. Formal SAT induction proved 34/34 reset and
  input-synchronizer bits and 4/4 EQY partitions passed (swapped-bit mutant caught). **Whole-chip RTL-to-routed-netlist
  equivalence is inconclusive** (300 s Yosys timeout and EQY Windows stack overflow `0xC00000FD`).
- **v4 fallback (tag `v4.0-fallback-20261207`):** passed Tiny Tapeout precheck with LibreLane 3.1.0.dev4. Extracted
  setup and hold closed at a 16.667 ns period across the three nominal corners (slow-corner setup +1.463 ns).
- **Hardware.** Silicon and RP2350 board measurements are **Pending**.

## External hardware

Use 3.3 V logic and a common ground. Add external components as the protocol requires, such as pull-ups for I2C or
open-drain buses, or a suitable transceiver for CAN, USB or another physical layer. Without a transceiver, the USB and CAN
demonstrations produce logic-level waveforms only.
