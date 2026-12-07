"""Decode pulse-width classes from a single-wire optical-envelope trace."""

from itertools import groupby

NEGATIVE_CONTROL = (2, 0x1)


def decode(words):
    assert words, "empty wire trace"
    runs = [(state, len(list(group))) for state, group in groupby(words)]
    assert runs[0] == (0, 2), f"missing two-cell idle, got {runs[0]}"
    assert len(runs) >= 3 and runs[1] == (1, 4), "missing four-cell sync mark"
    assert runs[2] == (0, 2), "missing two-cell sync space"
    body = runs[3:]
    assert len(body) == 16, f"expected eight mark/space pairs, got {len(body)} runs"
    raw = []
    for index in range(0, 16, 2):
        mark, space = body[index], body[index + 1]
        assert mark[0] == 1 and space[0] == 0, "mark/space alternation broken"
        assert mark[1] in (1, 2), f"illegal mark width {mark[1]}"
        raw.append(mark[1] - 1)
        if index < 14:
            assert space[1] == 1, f"illegal inter-bit space {space[1]}"
        else:
            assert space[1] >= 3, f"short trailing space {space[1]}"
    value = 0
    for bit in raw:
        value = (value << 1) | bit
    assert value == 0x6C, f"width-coded byte {value:#x} != 0x6c"
    return {
        "slug": "width_code_ir",
        "bits": len(raw),
        "value_hex": f"{value:02x}",
        "sync_mark_cells": 4,
        "coding": "pulse-width-mark",
    }
