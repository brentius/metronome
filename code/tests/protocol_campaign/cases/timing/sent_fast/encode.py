"""SENT (SAE J2716) fast-channel frame on O0.

One tick is one 3 us cell (180 chip cycles), the standard minimum. The frame is
a 56-tick sync pulse, a status nibble, two data nibbles and the CRC nibble.
Each nibble is 5 ticks low plus (7 + value) ticks high, i.e. 12 + value ticks
between falling edges.
"""
from __future__ import annotations

NAME = "sent_fast"
PERIOD = 180  # 3 us at 60 MHz

STATUS = 0x5
DATA = (0x3, 0xA)


def _crc4(nibbles):
    # SAE J2716 recommended CRC-4: poly x^4+x^3+x^2+1, seed 0101,
    # one trailing zero nibble (augmentation).
    crc = 0b0101
    bits = [(n >> i) & 1 for n in nibbles for i in (3, 2, 1, 0)] + [0] * 4
    for bit in bits:
        crc = (crc << 1) | bit
        if crc & 0x10:
            crc ^= 0x0D
        crc &= 0xF
    return crc


def build_case():
    from campaign import Case

    crc = _crc4(DATA)
    cells = [0] * 5 + [1] * 51  # sync: 5 ticks low, 51 ticks high
    for nibble in (STATUS, DATA[0], DATA[1], crc):
        assert 0 <= nibble <= 15
        cells += [0] * 5 + [1] * (7 + nibble)
    assert len(cells) == 128 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        f"SENT fast channel: 56-tick sync, status {STATUS:#x}, data "
        f"{DATA[0]:#x} {DATA[1]:#x}, CRC {crc:#x}; 3 us ticks modeled as cells",
    )
