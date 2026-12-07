"""Independent SSI absolute-encoder cell-grid decoder."""

N_CELLS = 56
PERIOD = 16
POSITION = 0x00A5C3
NEGATIVE_CONTROL = (5, 0b0010)


def _fail(message):
    raise AssertionError(message)


def _value(bits):
    value = 0
    for bit in bits:
        value = (value << 1) | bit
    return value


def decode(words):
    if not isinstance(words, (list, tuple)):
        _fail("words must be a sequence")
    if len(words) != N_CELLS:
        _fail(f"expected {N_CELLS} cell words, got {len(words)}")
    for index, word in enumerate(words):
        if not isinstance(word, int) or not 0 <= word <= 0xF:
            _fail(f"cell {index}: {word!r} is not a 4-bit GPIO word")
    w = list(words)

    if any(word & 0b1100 for word in w):
        _fail("O2/O3 are unused and must stay 0")

    if w[0] != 0b11 or w[1] != 0b11:
        _fail("pre-frame idle must be CLK=1 DATA=1")
    if w[54] != 0b01:
        _fail("post-frame pause must be CLK=1 DATA=0")
    if w[55] != 0b11:
        _fail("post-frame idle must be CLK=1 DATA=1")

    frame = w[2:54]
    low = []
    high = []
    for cycle in range(26):
        low_cell, high_cell = frame[2 * cycle], frame[2 * cycle + 1]
        if low_cell & 1:
            _fail(f"cycle {cycle}: CLK must be low before the rising edge")
        if not high_cell & 1:
            _fail(f"cycle {cycle}: missing CLK rising edge")
        low.append((low_cell >> 1) & 1)
        high.append((high_cell >> 1) & 1)

    if low[0] != 1:
        _fail("DATA must be high before the first rising edge")
    for cycle in range(1, 26):
        if high[cycle - 1] != low[cycle]:
            _fail(f"cycle {cycle}: DATA did not hold from launch to falling-edge sample")

    launched = high[:25]
    if launched[0] != 0:
        _fail("SSI start bit must be 0")
    position = _value(launched[1:25])
    if position != POSITION:
        _fail(f"position {position:#08x} != {POSITION:#08x}")
    if high[25] != 0:
        _fail("the extra rising edge must drive the end-of-frame 0 marker")

    return {
        "protocol": "SSI absolute encoder",
        "slug": "ssi_absolute_encoder",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "CLK", "O1": "DATA"},
        "framing": {
            "data_bits": 25,
            "start_bit": 0,
            "position_bits": 24,
            "clock_cycles": 26,
            "idle": "CLK=1 DATA=1",
            "launch_edge": "CLK rising",
            "sample_edge": "CLK falling",
        },
        "payload": {"position": position, "end_marker": 0},
        "checks": [
            "idle-high pre/post levels",
            "first falling latch and 26 rising/falling pairs",
            "launch-to-sample data hold",
            "start bit, 24-bit position and end marker",
        ],
        "scope": "bounded logic-level encoder response; no differential pair, Gray decode, parity or pause-time signoff",
    }
