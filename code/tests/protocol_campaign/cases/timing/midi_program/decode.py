"""Independent decoder for the bounded MIDI program-change message.

Checks 8N1 framing on both bytes, the status/data split and the message class.
No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (28, 0b0001)

STATUS = 0xC0
PROGRAM = 0x05


def decode(words):
    assert len(words) == 168, f"MIDI length {len(words)} != 168 cells"
    assert all((w & 0b1110) == 0 for w in words), "MIDI uses only O0"

    line = [w & 1 for w in words]
    assert line[:8] == [1] * 8, "MIDI missing idle mark before start bit"
    values = []
    for byte in range(2):
        base = 8 + byte * 80
        assert line[base:base + 8] == [0] * 8, f"MIDI start bit missing in byte {byte}"
        value = 0
        for i in range(8):
            block = line[base + 8 + 8 * i:base + 16 + 8 * i]
            assert len(set(block)) == 1, (
                f"MIDI byte {byte} data bit {i} has an edge inside the bit"
            )
            value |= block[0] << i
        assert line[base + 72:base + 80] == [1] * 8, (
            f"MIDI stop bit missing in byte {byte}"
        )
        values.append(value)

    status, program = values
    assert status == STATUS, f"MIDI status {status:#04x}, expected {STATUS:#04x}"
    assert program == PROGRAM, f"MIDI program {program:#04x}, expected {PROGRAM:#04x}"
    assert status & 0x80, "MIDI status byte must have bit 7 set"
    assert status & 0xF0 == 0xC0, "MIDI message is not Program Change"
    assert program < 0x80, "MIDI data byte must have bit 7 clear"

    return {
        "protocol": "midi",
        "baud": 31250,
        "message": "program_change",
        "channel": (status & 0x0F) + 1,
        "program": program,
        "framing": "8N1",
        "scope": "two-byte message TX waveform; no current loop, DIN connector, receiver or parser",
    }
