# `nec_repeat` — NEC infrared repeat envelope

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (push-pull envelope), other outputs idle low |
| Cell period | 3375 chip cycles = 56.25 µs at nominal 60 MHz (calculated) |
| Cells | 210 (160 mark + 40 space + 10 mark) |
| Framing | 9 ms leader mark, 2.25 ms space, 0.5625 ms closing mark |
| Payload | None: this is the NEC repeat code, not a 32-bit address/command frame |
| Role | Transmitter waveform only |

## Timing derivation

NEC repeat is 9 ms / 2.25 ms / 0.5625 ms. All three intervals are exact
multiples of a 56.25 µs cell (160 / 40 / 10 cells). The greatest common divisor
is 562.5 µs, which would need only 21 cells, but it would reduce the closing
burst to one cell and lose resolution; the finer 56.25 µs grid gives 210 cells
and stays inside the 240-cell limit. There is **no timing error** in this
representation, only a choice of grid resolution.

The 38 kHz carrier is **not** modelled. Cells hold the carrier envelope only; a
real LED driver, carrier generator, optical path, AGC receiver and repeat
decoder are out of scope. No electrical amplitude, current or optical power is
claimed.

## Decoder checks

- Exact 210-cell window and a single O0 signal.
- Exactly three runs in mark/space/mark order.
- Leader, gap and closing mark within ±1 cell of 160/40/10.
- Negative control: cell 5 (inside the leader mark) flipped, which splits the
  leader run and must make `decode` raise `AssertionError`.

## References

- [SB-Projects, NEC protocol](https://www.sbprojects.net/knowledge/ir/nec.php) —
  leader, repeat code and pulse-distance timings.
- [Vishay, Data Formats for IR Remote Control](https://www.vishay.com/docs/80071/dataform.pdf) —
  carrier-envelope context for consumer IR.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked only
by this independent cell decoder in software. No RTL, gate-level or hardware run
is claimed here.
