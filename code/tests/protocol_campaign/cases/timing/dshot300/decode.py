"""Independent decoder for the bounded DShot300 frame.

Measures the high time of each 8-cell bit, decodes 16 bits and checks the
throttle, telemetry flag and 4-bit CRC independently. No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (1, 0b0001)

THROTTLE = 0x155
TELEMETRY = 0


def _crc(value12):
    return (value12 ^ (value12 >> 4) ^ (value12 >> 8)) & 0xF


def decode(words):
    assert len(words) == 128, f"DShot300 length {len(words)} != 128 cells"
    assert all((w & 0b1110) == 0 for w in words), "DShot300 uses only O0"

    line = [w & 1 for w in words]
    bits = []
    for pos in range(0, 128, 8):
        cell = line[pos:pos + 8]
        high = 0
        while high < 8 and cell[high] == 1:
            high += 1
        assert high in (3, 6), f"DShot300 high time {high} cells at cell {pos}"
        assert cell[high:] == [0] * (8 - high), (
            f"DShot300 bit at cell {pos} has more than one high pulse"
        )
        bits.append(1 if high == 6 else 0)

    frame = 0
    for bit in bits:
        frame = (frame << 1) | bit
    throttle = frame >> 5
    telemetry = (frame >> 4) & 1
    crc = frame & 0xF
    value12 = (throttle << 1) | telemetry
    assert crc == _crc(value12), f"DShot300 CRC {crc:#x}, expected {_crc(value12):#x}"
    assert throttle == THROTTLE, f"DShot300 throttle {throttle}, expected {THROTTLE}"
    assert telemetry == TELEMETRY, f"DShot300 telemetry {telemetry}, expected {TELEMETRY}"

    return {
        "protocol": "dshot300",
        "throttle": throttle,
        "telemetry": telemetry,
        "crc_hex": f"{crc:x}",
        "bit_time_us": 3.333,
        "scope": "one throttle frame; no bidir telemetry, ESC response or motor model",
    }
