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

The v5.0 Option B working tree is based on `b48b735`. `md2_line.v` precomputes `tlt_m1` and `tlt_m2` against
`c_mod` and `c_mod2`, then selects via `eff_m2` or `mod2_selected(comm_start)`. `start_mod` is removed.
SHA-256 digests are listed in `wiki/EVIDENCE.md`.

- **Option B RTL simulation.** 12 v5 scenarios (340,882 cycles) and 4 audit cases (57,562 cycles) ran in full-chip
  Icarus lockstep against the Python reference model with 0 pin mismatches. sigrok-cli decoded USB-FS, CAN 2.0A and NEC
  IR from the RTL pin traces. The non-nominal feature suite passed 32 tests with 2 deselected. The v2 to v4 lockstep
  suite passed 27/27 (16 serial + 4+4+3 sharded). Configuration-split and CDC passed 14, Verilator lint passed 3 with
  0 `%Warning`, and `xinit` passed 25/25. The mutation suite killed 11/11 mutants. The model and replay-tool tests
  passed 106 and the quick replay passed 7/7.
- **Option B Yosys equivalence.** For defined 2-state inputs, Yosys proved 578/578 cells with `HAS_LCT=0` and
  603/603 with `HAS_LCT=1`, and rejected the negative control with 11 unproven cells. An unknown `MOD2_SEL` can yield
  4-state `tlt=3'bxxx` on the baseline and `tlt=3'b111` on Option B when both moduli exceed the taps.
- **v4 suites on `8b6f491`.** OpenOCD JTAG, Score compiler and library, auto-learner and flagship demos gave
  421 passed, 0 failed, 1 skipped (a slow Wiegand case, which passes when run separately) and 1 expected failure (an
  open HDLC stuffing gap). 2,106,803 full-chip RTL cycles matched the model with 0 mismatches. The auto-learner suite
  itself is model only. The Option B rerun is **Pending**.
- **Nominal-timing NEC IR on `b48b735`.** 4,470,353 cycles each on model and full-chip RTL with 0 mismatches and 0 core
  instructions, decoded by sigrok-cli from a baseband envelope without a 38 kHz carrier. The Option B rerun is **Pending**.
- **Hardcaml line unit.** Option B passed 438 directed checks, local self and proxy Yosys/EQY equivalence, mutation
  and Score checks. Linux CI `48085480752` built and proved the emitted Verilog for `b48b735`. Option B OCaml build,
  `dune runtest` and newly emitted `md2_line_hc.v` equivalence are **Pending** Linux CI.
- **Option B Lean proofs.** The ASIClib model passed 67 build jobs and the TMMASK, MOD2 and line-coding pin-level checks
  with 0 `sorry`/`admit`. Phase 3A (8,267 cycles) and Phase 3B (36,100 cycles across 7 pins, 0 core instructions)
  matched the Python cross-checks byte for byte. `asiclib rtl-equiv` ran and exited 0 with `SKIPPED (memories, 0.0 s)`.
  ASIClib `2cc9169` skips designs with SRAM memories or clock gates. Model fidelity rests on the generator and Python
  cross-checks.
- **v5.0 CI place and route.** Run `47983099250` failed slow-corner setup (12 violations, worst −1.236 ns). Run
  `48085480881` on `b48b735` with `GRT_DESIGN_REPAIR_MAX_WIRE_LENGTH: 0` **FAILED** at 60 MHz. Slow-corner setup worst
  slack was −1.229 ns, TNS −11.930 ns, with 30 violations (12 MOD2 `fired`, 18 `g_s[0].u.pos[7]`). Max-slew violations
  were 2,221 / 247 / 69 (slow/typ/fast) and 15 SRAM `A_DOUT` outputs exceeded max-cap (0.074–0.112 pF, limit 0.064 pF).
  Netgen LVS was clean, detailed routing reached 0 DRC in 10 iterations, IR drop was 0.480 mV VPWR / 0.192 mV VGND,
  and standard-cell area was 488,395 µm² (51.84%).
- **Option B physical flow.** The global-routing wire limit is 150 µm. SRAM output capacitance (~40/64 fF) and drive-1
  slew (~0.76/1.0 ns) are first-order estimates pending routed STA. 60 MHz slow-corner closure (`gds`), Tiny Tapeout
  `precheck`, routed `gl_test` and SDF, and post-GDS `rtl_eq_netlist` are **Pending**.
- **v4 fallback (tag `v4.0-fallback-20261207`):** passed Tiny Tapeout precheck with LibreLane 3.1.0.dev4. Extracted
  setup and hold closed at a 16.667 ns period across the three nominal corners (slow-corner setup +1.463 ns).
- **Hardware.** Silicon and RP2350 board measurements are **Pending**.

## External hardware

Use 3.3 V logic and a common ground. Add external components as the protocol requires, such as pull-ups for I2C or
open-drain buses, or a suitable transceiver for CAN, USB or another physical layer. Without a transceiver, the USB and CAN
demonstrations produce logic-level waveforms only.
