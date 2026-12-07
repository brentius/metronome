"""Independent HUB75 single-lane row-fragment cell-grid decoder."""

N_CELLS = 24
PERIOD = 14
ROW = 0xA5
NEGATIVE_CONTROL = (5, 0b1000)


def _fail(message):
    raise AssertionError(message)


def decode(words):
    if not isinstance(words, (list, tuple)):
        _fail("words must be a sequence")
    if len(words) != N_CELLS:
        _fail(f"expected {N_CELLS} cell words, got {len(words)}")
    for index, word in enumerate(words):
        if not isinstance(word, int) or not 0 <= word <= 0xF:
            _fail(f"cell {index}: {word!r} is not a 4-bit GPIO word")
    w = list(words)

    blank = 0b0100
    if w[0] != blank or w[1] != blank:
        _fail("pre-frame idle must be CLK=0 LAT=0 OE_N=1 R1=0")
    if w[22] != blank or w[23] != blank:
        _fail("post-frame idle must be blanked with CLK/LAT low")

    bits = []
    for column in range(8):
        low, high = w[2 + 2 * column], w[3 + 2 * column]
        if low & 1:
            _fail(f"column {column}: CLK must be low before the shift edge")
        if not high & 1:
            _fail(f"column {column}: missing CLK rising shift edge")
        if (low >> 1) & 1 or (high >> 1) & 1:
            _fail(f"column {column}: LAT must stay low during shifting")
        if not (low >> 2) & 1 or not (high >> 2) & 1:
            _fail(f"column {column}: OE_N must stay high while shifting")
        if ((low >> 3) & 1) != ((high >> 3) & 1):
            _fail(f"column {column}: R1 changed between setup and shift edge")
        bits.append((high >> 3) & 1)

    got = 0
    for bit in bits:
        got = (got << 1) | bit
    if got != ROW:
        _fail(f"row byte {got:#04x} != {ROW:#04x}")

    if (w[18] & 0b111) != 0b110:
        _fail("LAT pulse must be CLK=0 LAT=1 OE_N=1")
    if (w[19] & 0b111) != 0b100:
        _fail("LAT must return low while OE_N stays blanked")
    if w[20] != 0b1000:
        _fail("OE_N must go low with CLK/LAT low and R1 high")
    if w[21] != 0b1100:
        _fail("the fragment must blank again after the one-cell enable")

    for index, word in enumerate(w):
        if (word & 1) and not (word >> 2) & 1:
            _fail(f"cell {index}: CLK high while OE_N enabled")
        if (word >> 1) & 1 and not (word >> 2) & 1:
            _fail(f"cell {index}: LAT high while OE_N enabled")

    return {
        "protocol": "HUB75 row fragment (de facto panel interface)",
        "slug": "hub75_row_fragment",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "CLK", "O1": "LAT", "O2": "OE_N", "O3": "R1"},
        "framing": {
            "pixels": 8,
            "data_lane": "R1 only",
            "shift_edges": 8,
            "latch": "high after the last pixel while OE_N is blanked",
            "enable": "OE_N low for one cell",
        },
        "payload": {"row_byte": got},
        "checks": [
            "blank pre/post",
            "eight low/high shift pairs with LAT low and OE_N high",
            "LAT pulse and one-cell enable",
            "CLK/LAT never active while OE_N is low",
        ],
        "scope": "one-lane logic-level row fragment; no RGB scan, row address, BCM brightness or panel endpoint",
    }
