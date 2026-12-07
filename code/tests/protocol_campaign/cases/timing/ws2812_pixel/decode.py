"""Independent decoder for the bounded WS2812 pixel frame.

Measures each 6-cell bit's high time, recovers 24 GRB bits MSB first and checks
the colour. No encoder import.

The reset/latch gap (>= 50 us) is intentionally outside the capture window; this
decoder makes no claim about latching.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (13, 0b0001)

GREEN = 0x30
RED = 0x0F
BLUE = 0xA5


def decode(words):
    assert len(words) == 144, f"WS2812 length {len(words)} != 144 cells"
    assert all((w & 0b1110) == 0 for w in words), "WS2812 uses only O0"

    line = [w & 1 for w in words]
    bits = []
    for pos in range(0, 144, 6):
        cell = line[pos:pos + 6]
        high = 0
        while high < 6 and cell[high] == 1:
            high += 1
        assert high in (2, 4), f"WS2812 high time {high} cells at cell {pos}"
        assert cell[high:] == [0] * (6 - high), (
            f"WS2812 bit at cell {pos} has more than one high pulse"
        )
        bits.append(1 if high == 4 else 0)

    values = []
    for byte in range(3):
        value = 0
        for bit in bits[8 * byte:8 * byte + 8]:
            value = (value << 1) | bit
        values.append(value)

    green, red, blue = values
    assert (green, red, blue) == (GREEN, RED, BLUE), (
        f"WS2812 GRB {(green, red, blue)}, expected {(GREEN, RED, BLUE)}"
    )

    return {
        "protocol": "ws2812",
        "order": "GRB",
        "green": green,
        "red": red,
        "blue": blue,
        "bit_time_us": 1.2,
        "scope": "one 24-bit pixel waveform; no reset/latch gap, strip length, or receiver",
    }
