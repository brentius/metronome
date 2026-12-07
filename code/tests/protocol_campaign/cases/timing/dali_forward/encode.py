"""DALI forward frame (IEC 62386) as bi-phase Manchester on O0.

One Te half-bit is one 417 us cell, so a 833.3 us bit is two cells. The frame is
start bit + 8 address bits + 8 data bits (MSB first, Manchester) followed by
two stop bits held at the idle-high level.

Payload: address byte 0x82 (group 0, direct arc power), data 0xFE (level 254).
"""
from __future__ import annotations

NAME = "dali_forward"
PERIOD = 25020  # 417 us at 60 MHz

ADDRESS = 0x82
DATA = 0xFE


def _bit(value):
    # IEC 62386 DALI: idle is high; logical 1 is low-then-high, logical 0 is high-then-low.
    return [0, 1] if value else [1, 0]


def build_case():
    from campaign import Case, bits

    frame = [1] + bits(ADDRESS, 8) + bits(DATA, 8)  # start bit is a logical 1
    assert len(frame) == 17

    cells = [1, 1]  # idle high before start bit
    for bit in frame:
        cells += _bit(bit)
    cells += [1] * 4  # two idle-high stop bits (2 Te each)
    assert len(cells) == 40 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"DALI forward frame: start=1, address {ADDRESS:#04x}, data {DATA:#04x}, "
        "Manchester half-bits at 417 us cells, two idle stop bits",
    )
