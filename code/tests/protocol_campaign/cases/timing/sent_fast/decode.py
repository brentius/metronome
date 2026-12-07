"""Independent decoder for the bounded SENT fast-channel frame.

Measures falling-edge-to-falling-edge periods in ticks, checks the sync pulse,
recovers four nibbles, and recomputes the SAE J2716 CRC-4 over the data nibbles.
No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (8, 0b0001)

STATUS = 0x5
DATA = (0x3, 0xA)


def _crc4(nibbles):
    crc = 0b0101
    bits = [(n >> i) & 1 for n in nibbles for i in (3, 2, 1, 0)] + [0] * 4
    for bit in bits:
        crc = (crc << 1) | bit
        if crc & 0x10:
            crc ^= 0x0D
        crc &= 0xF
    return crc


def _runs(words):
    runs = []
    for word in words:
        level = word & 1
        if runs and runs[-1][0] == level:
            runs[-1][1] += 1
        else:
            runs.append([level, 1])
    return runs


def decode(words):
    assert len(words) == 128, f"SENT length {len(words)} != 128 cells"
    assert all((w & 0b1110) == 0 for w in words), "SENT uses only O0"

    runs = _runs(words)
    assert len(runs) == 10, f"SENT expected sync plus four nibbles, got {len(runs)} runs"
    assert [r[0] for r in runs] == [0, 1] * 5, "SENT run polarity/order"
    assert runs[0][1] == 5, "SENT nibble fixed low time must be 5 ticks"
    assert runs[1][1] == 51, f"SENT sync high {runs[1][1]} ticks, expected 51 (56 total)"

    nibbles = []
    for low, high in zip(runs[2::2], runs[3::2]):
        assert low[1] == 5, "SENT nibble fixed low time must be 5 ticks"
        period = low[1] + high[1]
        assert 12 <= period <= 27, f"SENT nibble period {period} ticks outside 12..27"
        nibbles.append(period - 12)

    status, data0, data1, crc = nibbles
    assert status == STATUS, f"SENT status {status:#x}, expected {STATUS:#x}"
    assert (data0, data1) == DATA, f"SENT data {(data0, data1)}, expected {DATA}"
    assert crc == _crc4([data0, data1]), (
        f"SENT CRC {crc:#x}, expected {_crc4([data0, data1]):#x}"
    )

    return {
        "protocol": "sent_fast",
        "tick_cells": 1,
        "status_hex": f"{status:x}",
        "data_hex": f"{data0:x}{data1:x}",
        "crc_hex": f"{crc:x}",
        "scope": "one fast-channel frame; no slow channel, pause pulse or receiver",
    }
