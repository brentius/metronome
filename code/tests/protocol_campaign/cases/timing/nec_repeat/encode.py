"""NEC IR repeat frame as a bounded mark/space envelope on O0.

The 38 kHz carrier is not generated; each cell is the carrier envelope (mark =
LED driven, space = idle). All three intervals are exact multiples of a
56.25 us cell:

    9000 us mark  -> 160 cells
    2250 us space ->  40 cells
     562.5 us mark -> 10 cells
"""
from __future__ import annotations

NAME = "nec_repeat"
PERIOD = 3375  # 56.25 us at 60 MHz, calculated

# NEC repeat: 9 ms burst, 2.25 ms gap, 562.5 us closing burst.
MARK = 160
SPACE = 40
TAIL = 10


def build_case():
    from campaign import Case

    cells = [1] * MARK + [0] * SPACE + [1] * TAIL
    assert len(cells) <= 240 and PERIOD >= 12
    return Case(
        NAME,
        PERIOD,
        tuple(cells),
        "NEC IR repeat envelope: 9 ms / 2.25 ms / 562.5 us at 56.25 us cells; "
        "38 kHz carrier not modelled",
    )
