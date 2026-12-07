"""WS2812/NeoPixel one-pixel frame on O0.

A bit is 6 cells of 200 ns (1.2 us, nominal 1.25 us). A zero has a 2-cell
(400 ns) high time; a one has a 4-cell (800 ns) high time. 24 bits are sent
GRB, MSB first: G=0x30, R=0x0F, B=0xA5.
"""
from __future__ import annotations

NAME = "ws2812_pixel"
PERIOD = 12  # 200 ns at 60 MHz

GREEN = 0x30
RED = 0x0F
BLUE = 0xA5


def build_case():
    from campaign import Case, bits

    payload = []
    for value in (GREEN, RED, BLUE):
        payload += bits(value, 8)

    cells = []
    for bit in payload:
        high = 4 if bit else 2
        cells += [1] * high + [0] * (6 - high)
    assert len(cells) == 144 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"WS2812 one pixel: GRB {GREEN:#04x} {RED:#04x} {BLUE:#04x}, "
        "400/800 ns high times in 1.2 us bit cells",
    )
