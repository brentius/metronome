# `rc5_manchester` — Philips RC-5 bi-phase frame

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (push-pull envelope) |
| Cell period | 26 700 chip cycles = 445 µs at 60 MHz (calculated) |
| Cells | 56 (14 bits × 4 cells) |
| Half-bit | 2 cells = 890 µs (nominal 889 µs, +0.11 % quantisation) |
| Coding | Bi-phase: 1 = idle then burst; 0 = burst then idle |
| Frame | S1=1, S2/field=1, toggle=0, address `0x05`, command `0x35` |
| Role | Transmitter waveform only |

## Timing derivation

RC-5 has a 1.778 ms bit split into two 889 µs half-bits. This vector rounds
each 444.5 µs quarter-bit to a 445 µs cell, for a 890 µs half-bit. The four
cells per bit give 56 cells, sent MSB first in the original 14-bit RC-5 form.

The 36 kHz carrier and its 25–33 % duty cycle are **not** modelled. Cells are
the demodulated envelope, and no optical link, AGC or receiver is claimed.

## Decoder checks

- Exact 56-cell window and a single O0 signal.
- Every 4-cell bit has two constant, opposite 2-cell halves.
- Recovered start, field, toggle, address and command match the documented
  frame.
- Negative control: cell 0 (first half of the start bit) flipped, making the
  first half non-constant and must raise `AssertionError`.

## References

- [SB-Projects, Philips RC-5 protocol](https://www.sbprojects.net/knowledge/ir/rc5.php) —
  14-bit frame, bi-phase polarity and MSB-first fields.
- [ST AN2957, RC5 transmitter](https://www.st.com/resource/en/application_note/an2957-implementing-an-rc5-infrared-transmitter-using-the-ir-timer-modulator-of-the-stm8l10x-microcontroller-stmicroelectronics.pdf) —
  Manchester coding and frame header.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
