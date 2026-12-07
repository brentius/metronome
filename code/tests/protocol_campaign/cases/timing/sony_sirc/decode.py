"""Independent decoder for the bounded Sony SIRC frame.

Recovers 12 pulse-width bits from O0, checks the header and bit spacing, then
reassembles the command and device fields. No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (50, 0b0001)

COMMAND = 0x15
DEVICE = 0x1A


def decode(words):
    assert len(words) == 210, f"SIRC length {len(words)} != 210 cells"
    assert all((w & 0b1110) == 0 for w in words), "SIRC uses only O0"

    bit = [w & 1 for w in words]
    assert bit[0:24] == [1] * 24, "SIRC header mark must be 24 cells (2.4 ms)"
    assert bit[24:30] == [0] * 6, "SIRC header space must be 6 cells (0.6 ms)"

    pos = 30
    payload = []
    for _ in range(12):
        mark = 0
        while pos < len(bit) and bit[pos] == 1:
            mark += 1
            pos += 1
        assert mark in (6, 12), f"SIRC mark {mark} cells, expected 6 or 12"
        assert bit[pos:pos + 6] == [0] * 6, "SIRC inter-bit space must be 6 cells"
        pos += 6
        payload.append(1 if mark == 12 else 0)

    assert pos == len(bit), "SIRC trailing cells outside the 12-bit frame"
    command = sum(payload[i] << i for i in range(7))
    device = sum(payload[7 + i] << i for i in range(5))
    assert command == COMMAND, f"SIRC command {command:#x}, expected {COMMAND:#x}"
    assert device == DEVICE, f"SIRC device {device:#x}, expected {DEVICE:#x}"

    return {
        "protocol": "sony_sirc",
        "command_hex": f"{command:02x}",
        "device_hex": f"{device:02x}",
        "bits": payload,
        "carrier": "not modelled; cells are the 40 kHz envelope",
        "scope": "one 12-bit frame, no repeats and no receiver",
    }
