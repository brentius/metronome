"""Philips RC-5 14-bit frame as bi-phase (Manchester) on O0.

Each half-bit is two 445 us cells, so a 1.778 ms bit is four cells and the
whole frame is 56 cells. A logical 1 is idle (0) then burst (1); a logical 0 is
burst then idle. The 36 kHz carrier is not generated.
"""
from __future__ import annotations

NAME = "rc5_manchester"
PERIOD = 26700  # 445 us at 60 MHz; two cells per 889 us half-bit

START = 1
FIELD = 1          # 1 = lower command field 0..63
TOGGLE = 0
ADDRESS = 0x05
COMMAND = 0x35


def _bit(value):
    return [0, 0, 1, 1] if value else [1, 1, 0, 0]


def build_case():
    from campaign import Case, bits as to_bits

    frame = [START, FIELD, TOGGLE]
    frame += to_bits(ADDRESS, 5)
    frame += to_bits(COMMAND, 6)
    assert len(frame) == 14

    cells = []
    for bit in frame:
        cells += _bit(bit)
    assert len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        "RC-5 14-bit bi-phase: S1/S2=1, field=1, toggle=0, address 0x05, "
        "command 0x35, 889 us half-bits at 445 us cells",
    )
