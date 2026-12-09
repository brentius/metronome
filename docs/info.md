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

The archived results are for Option B at revision `7784a2f`. The source digests and full evidence are in
`wiki/EVIDENCE.md`.

- **RTL and protocol checks.** Full-chip Icarus lockstep against the Python model passed 27/27 v2–v4 scenarios.
  The v5 feature suite passed 32 fast model and RTL tests. Two nominal NEC tests passed at 562.5 µs per unit,
  with 4,470,353 cycles in each run, 0 pin mismatches,
  and 0 core instructions counted in the model. The transmit envelope decoded at its original timing and has no
  38 kHz carrier. The v4 regression on Option B recorded 421 passes, 0 failures, 1 skipped slow Wiegand test and
  1 expected HDLC G6 failure, with 2,106,803 compared full-chip RTL cycles and 0 mismatches.
- **Tiny Tapeout CI and extracted timing.** On run `48204384969`, `gds`, `precheck` and `gl_test` passed.
  Precheck passed all 10 checks with 0 SG13CMOS5L DRC items. The gate smoke test passed over 159,376.958 ns.
  The workflow concluded `failure` because the optional `viewer` deployment received HTTP 404 with Pages disabled.
  The separate `test` and `docs` workflows passed on runs `48204384925` and `48204385064`.
- **60 MHz STA.** At 16.667 ns, setup worst slack was +0.428118 / +4.698766 / +5.926480 ns and hold worst
  slack was +0.518833 / +0.225774 / +0.051899 ns (slow/typical/fast). Setup, hold, capacitance and fanout each
  had 0 violations. STA reported 14 / 8 / 8 max-slew violations, including eight common data SRAM
  `A_BM[31:24]` pins and six slow-corner standard-cell pins. The flow bypassed the checker using
  `MAX_SLEW_VIOLATION_CORNERS=[""]`. Magic extraction reported 226 overlaps involving SRAM LEF obstructions
  under PDN straps with `ERROR_ON_ILLEGAL_OVERLAPS=false`. DRT reported 0 DRC and 0 antenna violations. Netgen LVS
  reported `Circuits match uniquely`.
- **Routed simulation.** All 38 primary zero-delay and three-corner SDF runs matched the model over 1,058,427
  compared cycles, comparing settled outputs 8 ns after each rising edge. Three separate USB-FS replays matched the
  batched captures byte for byte. sigrok-cli decoded the zero-delay routed captures: USB DATA0 `FF FF 00 05` and
  CAN ID `0x2A3` with data `00 78`, plus NEC address `0x59/0xA6` and command `0x16/0xE9` on a 75× time-stretched VCD.
  Icarus uses zero-initialized behavioural SRAM, omits SRAM timing and cell-to-cell interconnect, and reports 4,076
  unsupported timing-check warnings per SDF annotation.
- **Structural CDC and formal checks.** The routed CDC check found 16/16 two-stage input synchronizers, 2 raw-reset
  sinks, 32 waivers traced to synchronized-reset AND gating, and 0 exceptions. The extracted reset and synchronizer
  cones proved 34/34 bits and passed 4/4 EQY-generated partitions. Whole-chip equivalence is **Inconclusive**
  after a 300 s mapped Yosys timeout and EQY partitioning stack overflow `0xC00000FD`.
  Hardcaml Linux CI `48204384955` passed 272/272 Yosys cells and 104/104 EQY partitions for the emitted line unit
  and rejected all 8 mutants in each of self, proxy and emitted modes. ASIClib Lean proved bounded pin scenarios
  on the generated model with 0 `sorry`/`admit`. `asiclib rtl-equiv` reported `SKIPPED (memories, 0.0 s)`.
- **Hardware measurements.** Fabricated silicon and RP2350 demo-board measurements are **Pending**.

## External hardware

Use 3.3 V logic and a common ground. Add external components as the protocol requires, such as pull-ups for I2C or
open-drain buses, or a suitable transceiver for CAN, USB or another physical layer. Without a transceiver, the USB and CAN
demonstrations produce logic-level waveforms only.
