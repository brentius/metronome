"""IrDA SIR (115.2 kbit/s) serial frame on O0.

An 8.68 us bit is quantised to 16 cells of 0.55 us (8.8 us). A logic 0 is a
1.65 us pulse (3 cells) at the start of the bit; a logic 1 has no pulse. The
frame is start bit 0, byte 0x4B LSB first, stop bit 1.
"""
from __future__ import annotations

NAME = "irda_sir"
PERIOD = 33  # 0.55 us at 60 MHz

BYTE = 0x4B


def _slot(bit):
    return [1 - bit] * 3 + [0] * 13


def build_case():
    from campaign import Case, bits

    payload = [0] + bits(BYTE, 8, lsb=True) + [1]
    cells = []
    for bit in payload:
        cells += _slot(bit)
    assert len(cells) == 160
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"IrDA SIR 115.2 kbit/s: start + byte {BYTE:#04x} (LSB first) + stop, "
        "3-cell pulse for 0 at 0.55 us cells; optical pulse only",
    )
