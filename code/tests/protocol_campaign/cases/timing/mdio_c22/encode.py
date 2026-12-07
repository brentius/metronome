"""IEEE 802.3 clause 22 MDIO read frame on O0 (MDC) and O1 (MDIO).

MDC is 2.5 MHz: one 12-cycle cell per half-bit (200 ns). MDIO changes on the
falling edge and is sampled on the rising edge. The 64-bit frame is 32 preamble
ones, ST=01, OP=10 (read), PHY 5, register 2, turnaround 1 then 0, and 16 data
bits 0xBEEF. O1 is open-drain: a 1 releases the line.
"""
from __future__ import annotations

NAME = "mdio_c22"
PERIOD = 12  # 200 ns half-bit at 60 MHz

PHY = 5
REGISTER = 2
DATA = 0xBEEF


def build_case():
    from campaign import Case, bits

    frame = [1] * 32
    frame += [0, 1]  # start of frame
    frame += [1, 0]  # read opcode
    frame += bits(PHY, 5)
    frame += bits(REGISTER, 5)
    frame += [1, 0]  # master release, PHY drives 0
    frame += bits(DATA, 16)
    assert len(frame) == 64

    cells = []
    for bit in frame:
        cells.append(0 | (bit << 1))  # MDC low half
        cells.append(1 | (bit << 1))  # MDC high half, sampled here
    assert len(cells) == 128 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"MDIO clause 22 read at 2.5 MHz: PHY {PHY}, register {REGISTER}, "
        f"data {DATA:#06x}; MDC O0, open-drain MDIO O1",
        od_mask=0b10,
    )
