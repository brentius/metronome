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

The final v5.0 RTL has SHA-256 `7e8ecf799913ecb569636049ae916d817f584aac2e9d73c80cb7715c8573ef54`
(`src/project.v`) and `8e221599c85a5d5dd0a0b9303acd17da0359defbd554236869ae2c4d50ec714b` (`src/md2_core.v`).

- **v5.0 final RTL, simulation:** 12 v5 scenarios (340,882 cycles) and 4 audit cases (57,562 cycles) ran in full-chip
  Icarus lockstep against the Python reference model with 0 pin mismatches. sigrok-cli decoded USB-FS, CAN 2.0A and NEC
  IR from the RTL pin traces. The 27 v2 to v4 lockstep scenarios, 14 configuration-split and CDC tests and Verilator lint also
  pass. The `xinit` flop inventory and power-up simulations (`25 passed`), all `11/11` `mutate_v3.py` mutants, the model and
  replay-tool tests (`106 passed`) and the 7-demo quick replay also pass.
- **v5.0 final RTL, local synthesis replica (Yosys 0.70+190):** 26,382 cells, 359,574 µm², 2,462 configuration latches
  and 11 replicated freeze flops with a maximum fanout of 57. This is not placed or timed.
- **Earlier v5 RTL only:** the v4 suites (OpenOCD JTAG, Score compiler and library, auto-learner, tri-protocol hub)
  passed before the final freeze-flop split and have not been re-run since.
- **v5.0, pending:** the public `gds.yaml` run (power grid, 60 MHz routed setup, precheck), gate-level simulation,
  Hardcaml Linux CI, ASIClib formalization and the nominal-timing NEC RTL case.
- **v4 fallback (tag `v4.0-fallback-20261207`):** passed Tiny Tapeout precheck with LibreLane 3.1.0.dev4. Extracted
  setup and hold closed at a 16.667 ns period across the three nominal corners (slow-corner setup +1.463 ns).
- **Hardware:** no silicon or RP2350 board measurement exists yet.

## External hardware

Use 3.3 V logic and a common ground. Add external components as the protocol requires, such as pull-ups for I2C or
open-drain buses, or a suitable transceiver for CAN, USB or another physical layer. Without a transceiver, the USB and CAN
demonstrations produce logic-level waveforms only.
