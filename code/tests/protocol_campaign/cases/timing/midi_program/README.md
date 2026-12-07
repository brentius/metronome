# `midi_program` — MIDI Program Change message

## What is on the wire

| Item | Value |
|---|---|
| Pin | O0 (TTL/3.3 V logic-level UART TX) |
| Cell period | 240 chip cycles = 4 µs at 60 MHz (exact) |
| Cells | 168 (8 idle mark cells + two 10-bit frames × 8 cells) |
| Bit time | 8 cells = 32 µs (31.25 kbit/s, exact) |
| Framing | 8N1: start 0, 8 data bits LSB first, stop 1 |
| Payload | status `0xC0` (Program Change, channel 1), data `0x05` (program 5) |
| Role | Transmitter only |

## Timing derivation

A 4 µs cell is exactly 240 chip cycles and one eighth of a MIDI bit, so both
bytes use native 31.25 kbit/s timing with no quantisation. Program Change is a
complete two-byte MIDI message; no running status, SysEx, real-time bytes or
multi-message stream is included.

MIDI's physical layer is a 5 mA current loop with an opto-isolated receiver.
Only the UART logic waveform is modelled; no current loop, DIN wiring, receiver
or message parser is claimed.

## Decoder checks

- Exact 168-cell window and a single O0 signal, starting with 8 idle mark cells (`1`).
- Both frames have a 0 start bit, eight constant 8-cell data bits (no edge
  inside a bit) and a 1 stop bit.
- Recovered bytes equal `0xC0 0x05`, the status has bit 7 set and the
  Program Change opcode, and the data byte has bit 7 clear.
- Negative control: cell 28 (inside the second data bit of the status byte)
  flipped, splitting that bit block and must make `decode` raise
  `AssertionError`.

## References

- [MIDI Association, MIDI 1.0 detailed specification](https://midi.org/midi-1-0-detailed-specification) —
  31.25 kbit/s, 8N1 framing and status/data byte rules.
- [MIDI Association, message tables](https://midi.org/expanded-midi-1-0-messages-list) —
  Program Change opcode `0xC0`.
- [Jane Street protocol emulator brief](https://blog.janestreet.com/protocol-emulator-asic-competition/) —
  campaign constraints.

Evidence class: timings calculated from the published protocol and checked by
the independent decoder in software only. No RTL, gate-level or hardware run is
claimed here.
