"""LIN 2.x header waveform on O0: break, sync 0x55 and PID 0x6A.

A 19.2 kbit/s bit is five 625-cycle cells (52.083 us). The break is 13
dominant (low) bit times, followed by one recessive delimiter bit, the 0x55
sync byte and the protected identifier byte, each 8N1.
"""
from __future__ import annotations

NAME = "lin_header"
PERIOD = 625  # 10.4167 us at 60 MHz; five cells per 19.2 kbit/s bit

PID = 0x6A


def _byte(value, bits):
    cells = [0] * 5  # start bit (dominant)
    cells += [b for b in bits(value, 8, lsb=True) for _ in range(5)]
    cells += [1] * 5  # stop bit (recessive)
    return cells


def build_case():
    from campaign import Case, bits

    cells = [0] * 65  # 13-bit break
    cells += [1] * 5  # break delimiter
    cells += _byte(0x55, bits)
    cells += _byte(PID, bits)
    assert len(cells) == 170 and len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        "LIN header at 19.2 kbit/s: 13-bit break, delimiter, sync 0x55, "
        "PID 0x6A (parity protected), 8N1 at five cells per bit",
    )
