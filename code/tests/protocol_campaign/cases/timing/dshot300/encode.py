"""DShot300 digital throttle frame on O0.

Each bit is 8 cells of 416.67 ns (25 chip cycles). A one has a 2.5 us high time
(6 cells), a zero a 1.25 us high time (3 cells); the rest of the 3.333 us bit is
low. Frame: 11-bit throttle, 1-bit telemetry request, 4-bit CRC, MSB first.
"""
from __future__ import annotations

NAME = "dshot300"
PERIOD = 25  # 416.67 ns at 60 MHz

THROTTLE = 0x155
TELEMETRY = 0


def _crc(value12):
    return (value12 ^ (value12 >> 4) ^ (value12 >> 8)) & 0xF


def build_case():
    from campaign import Case, bits

    value12 = (THROTTLE << 1) | TELEMETRY
    frame = (value12 << 4) | _crc(value12)
    cells = []
    for bit in bits(frame, 16):
        high = 6 if bit else 3
        cells += [1] * high + [0] * (8 - high)
    assert len(cells) == 128 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"DShot300: throttle {THROTTLE}, telemetry 0, CRC {_crc(value12):#x}; "
        "1.25/2.5 us high times at 416.67 ns cells",
    )
