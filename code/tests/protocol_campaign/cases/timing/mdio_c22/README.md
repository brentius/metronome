# `mdio_c22` — IEEE 802.3 clause 22 MDIO read

## What is on the wire

| Item | Value |
|---|---|
| Pins | O0 = MDC, O1 = MDIO (open-drain, released for 1) |
| Cell period | 12 chip cycles = 200 ns at 60 MHz (exact) |
| Cells | 128 (64 bits × low/high half) |
| MDC | 2.5 MHz (400 ns bit, two 200 ns halves) |
| Frame | 32-bit preamble `FFFF FFFF`, ST=01, OP=10 (read), PHY `5`, register `2`, TA 1→0, data `0xBEEF` |
| Role | MAC/station-manager transmitter; PHY data is replayed, not generated dynamically |

## Timing derivation

A bit at the 2.5 MHz MDC maximum is 400 ns, exactly two 12-cycle cells. MDIO
is launched on the falling edge and sampled on the rising edge, and the decoder
verifies both halves carry the same value. The 64-bit frame is exactly 128
cells inside the 240-cell limit.

`od_mask = 0b10` marks MDIO as open-drain: the case table holds a 1 for the
released state and the expect stage releases that pin. Clause 45, preamble
suppression, dynamic PHY response, and the electrical pull-up/threshold
behaviour are out of scope.

## Decoder checks

- Exact 128-cell window and only O0/O1 driven.
- MDC is low then high for every bit, with MDIO constant across each bit.
- Preamble, start-of-frame, read opcode, PHY address, register address and
  turnaround all match clause 22.
- The 16 data bits equal `0xBEEF`.
- Negative control: cell 121 (MDIO high half of frame bit 60) flipped, which
  both breaks the half-bit equality and changes the data word, and must raise
  `AssertionError`.

## References

- [IEEE 802.3 Ethernet working group](https://www.ieee802.org/3/) — clause 22
  management frame, MDC/MDIO timing.
- [Microchip, MDIO interface](https://ww1.microchip.com/downloads/en/AppNotes/00001983B.pdf) —
  frame fields and turnaround.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published standard and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here. MDIO also has a Score-library implementation
(`code/score/lib/mdio.score`); this case is a separate campaign vector.
