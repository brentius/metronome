"""DMX512 (ANSI E1.11) break, MAB, start code and one slot on O0.

A 4 us cell is one 250 kbit/s bit. The frame is a 23-cell (92 us) break, a
3-cell (12 us) mark-after-break, the 0x00 start code and slot 1 = 0x7F, both
8N1 with two stop bits.
"""
from __future__ import annotations

NAME = "dmx512_slot"
PERIOD = 240  # 4 us at 60 MHz

START_CODE = 0x00
SLOT = 0x7F


def _byte(value, bits):
    cells = [0]  # start bit
    cells += bits(value, 8, lsb=True)
    cells += [1, 1]  # two stop bits
    return cells


def build_case():
    from campaign import Case, bits

    cells = [0] * 23  # 92 us break
    cells += [1] * 3  # 12 us mark after break
    cells += _byte(START_CODE, bits)
    cells += _byte(SLOT, bits)
    assert len(cells) == 48 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        "DMX512 at 250 kbit/s: 92 us break, 12 us MAB, null start code, "
        f"slot 1 = {SLOT:#04x}, 8N2 framing",
    )
