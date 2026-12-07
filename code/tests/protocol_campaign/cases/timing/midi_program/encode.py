"""MIDI 1.0 serial message on O0: Program Change 0xC0, program 0x05.

MIDI runs at 31.25 kbit/s with 8N1 framing. A 4 us cell makes one 32 us bit
eight cells, and the two-byte message 160 cells. MIDI is a current-loop UART at
the physical layer; only the TX logic waveform is modelled.
"""
from __future__ import annotations

NAME = "midi_program"
PERIOD = 240  # 4 us at 60 MHz

STATUS = 0xC0  # program change, channel 1
PROGRAM = 0x05


def _byte(value, bits):
    cells = [0] * 8  # start bit
    cells += [b for b in bits(value, 8, lsb=True) for _ in range(8)]
    cells += [1] * 8  # stop bit
    return cells


def build_case():
    from campaign import Case, bits

    cells = [1] * 8 + _byte(STATUS, bits) + _byte(PROGRAM, bits)
    assert len(cells) == 168 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"MIDI 1.0 31.25 kbit/s 8N1: program change {STATUS:#04x} channel 1, "
        f"program {PROGRAM:#04x}, two complete bytes",
    )
