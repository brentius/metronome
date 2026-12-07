"""Sony SIRC 12-bit frame as a pulse-width-coded IR envelope on O0.

Cells are 100 us. The 40 kHz carrier is not generated; a mark is a driven
envelope and a space is idle.

    header: 2.4 ms mark + 0.6 ms space
    bit 0:  0.6 ms mark + 0.6 ms space
    bit 1:  1.2 ms mark + 0.6 ms space

Payload: command 0x15 (7 bits, LSB first) then device 0x1A (5 bits, LSB first).
"""
from __future__ import annotations

NAME = "sony_sirc"
PERIOD = 6000  # 100 us at 60 MHz

COMMAND = 0x15
DEVICE = 0x1A


def build_case():
    from campaign import Case, bits

    cells = [1] * 24 + [0] * 6  # 2.4 ms header mark, 0.6 ms space
    payload = bits(COMMAND, 7, lsb=True) + bits(DEVICE, 5, lsb=True)
    for bit in payload:
        cells += [1] * (12 if bit else 6) + [0] * 6
    assert len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"Sony SIRC 12-bit: command {COMMAND:#04x}, device {DEVICE:#04x}, "
        "2.4/0.6 ms header, 0.6/1.2 ms pulse-width bits at 100 us cells",
    )
