"""Independent decoder for the bounded NEC repeat envelope.

Checks only the documented cell runs. It does not import the encoder, the
assembler or the chip model, and makes no carrier or optical claim.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (5, 0b0001)
TOL = 1


def _runs(words):
    runs = []
    for word in words:
        level = word & 1
        if runs and runs[-1][0] == level:
            runs[-1][1] += 1
        else:
            runs.append([level, 1])
    return runs


def decode(words):
    assert len(words) == 210, f"NEC repeat length {len(words)} != 210 cells"
    assert all((w & 0b1110) == 0 for w in words), "NEC repeat uses only O0"

    runs = _runs(words)
    assert len(runs) == 3, f"NEC repeat must be mark/space/mark, got {len(runs)} runs"
    assert [r[0] for r in runs] == [1, 0, 1], "NEC repeat mark/space order"

    leader, gap, tail = (r[1] for r in runs)
    assert abs(leader - 160) <= TOL, f"leader mark {leader} cells, expected 160"
    assert abs(gap - 40) <= TOL, f"repeat gap {gap} cells, expected 40"
    assert abs(tail - 10) <= TOL, f"closing mark {tail} cells, expected 10"

    return {
        "protocol": "nec_repeat",
        "leader_mark_us": round(leader * 56.25, 2),
        "repeat_gap_us": round(gap * 56.25, 2),
        "closing_mark_us": round(tail * 56.25, 2),
        "carrier": "not modelled; cells are the 38 kHz envelope",
        "scope": "repeat frame only, no address/command payload, no receiver",
    }
