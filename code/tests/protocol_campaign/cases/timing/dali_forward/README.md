# `dali_forward` — DALI forward frame (Manchester)

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (push-pull logic-level waveform) |
| Cell period | 25 020 chip cycles = 417 µs at 60 MHz (calculated) |
| Cells | 40 (2 idle-high cells + 34 Manchester half-bits + 4 idle stop cells) |
| Bit time | 2 cells = 834 µs (nominal 833.33 µs, +0.08 %) |
| Coding | Manchester: 1 = low→high, 0 = high→low |
| Frame | start = 1, address `0x82` (group 0, DAPC), data `0xFE` (level 254), two idle stop bits |
| Role | Control-device transmitter only |

## Timing derivation

DALI runs at 1200 bit/s with Te = 416.67 µs half-bits. One 417 µs cell per
half-bit makes a bit two cells and the 19-bit forward frame 38 cells, far below
the 240-cell limit. The 0.08 % half-bit stretch is the only quantisation. This
is a complete forward frame; backward frames, the 16 V bus and inter-frame
gaps are out of scope.

The bus is modelled only as a logic waveform. No 16 V signalling, opto-coupler,
bus power supply, collision behaviour or device response is claimed.

## Decoder checks

- Exact 40-cell window starting with two idle-high cells and a single O0 signal.
- All 17 Manchester pairs have a mid-bit transition (no glitches or repeats).
- The two stop bits occupy four idle-high cells.
- Start bit, address byte and data byte match the documented frame; level 255
  (reserved) would be rejected.
- Negative control: cell 6 (first half of address bit 1) flipped, making that
  Manchester pair constant, must raise `AssertionError`.

## References

- [Microchip AN1465, DALI interface](https://ww1.microchip.com/downloads/en/AppNotes/01465A.pdf) —
  forward-frame fields, Manchester polarity and Te timing.
- [Pico Technology, decoding DALI](https://www.picotech.com/library/knowledge-bases/oscilloscopes/dali-serial-protocol-decoding) —
  38 Te forward frame and idle stop bits.
- [IEC 62386 series](https://webstore.iec.ch/publication/6720) — normative DALI
  standard (paywalled; consulted via the application notes above).
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
