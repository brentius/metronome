# `sent_fast` — SENT (SAE J2716) fast-channel frame

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (single-wire sensor output waveform) |
| Cell period | 180 chip cycles = 3 µs at 60 MHz (the standard minimum tick) |
| Cells | 128 |
| Sync | 5 ticks low (≥ 5 required) + 51 ticks high = 56 ticks falling-edge to falling-edge |
| Nibbles | status `0x5`, data `0x3`, `0xA`, CRC `0x6`; period = 12 + value ticks |
| Framing | Each nibble is 5 ticks low then (7 + value) ticks high |
| Role | Sensor transmitter only |

## Timing derivation

A 3 µs tick is both the SENT minimum unit time and exactly 180 chip cycles, so
this frame is at native timing with no quantisation. The frame is
56 + (12+5) + (12+3) + (12+10) + (12+6) = 128 ticks. The CRC is the SAE J2716
recommended CRC-4 (polynomial x⁴+x³+x²+1, seed `0101`, zero-nibble
augmentation) over the two data nibbles only, not the status nibble.

The line is a logic-level reconstruction. Open-drain/high-impedance drive,
the optional pause pulse, slow-channel messages, tick tolerance and the
receiver's clock recovery are out of scope.

## Decoder checks

- Exact 128-cell window and a single O0 signal.
- Exactly ten runs alternating low/high: sync plus four nibbles.
- Sync is 5 low + 51 high ticks; every nibble has 5 low ticks and a 12–27 tick
  period.
- Status and both data nibbles match the documented payload; the CRC is
  recomputed from the data nibbles.
- Negative control: cell 8 (inside the sync high pulse) flipped, splitting the
  sync run and must make `decode` raise `AssertionError`.

## References

- [SAE J2716 SENT information report (2016)](https://i7.antpedia.com/standard/files/pdfs_ora/20221211/sae/SAE%20J2716-2016.pdf) —
  sync, nibble encoding and CRC definition.
- [Microchip SENT module reference manual](https://ww1.microchip.com/downloads/aemDocuments/documents/OTH/ProductDocuments/ReferenceManuals/70005145b.pdf) —
  5-tick fixed low time, 12 + value periods, CRC.
- [NXP AN4856, SENT/SPC driver](https://www.nxp.com/docs/en/application-note/AN4856.pdf) —
  frame sequence and CRC coverage.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
