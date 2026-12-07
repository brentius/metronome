"""Independent 74HC595 shift-and-latch cell-grid decoder."""

N_CELLS = 40
PERIOD = 12
VALUE = 0xC3A5
NEGATIVE_CONTROL = (7, 0b0001)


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

    idle = 0b1000
    if w[0] != idle or w[1] != idle:
        _fail("pre-frame idle must be SER=0 SRCLK=0 RCLK=0 OE_N=1")
    if w[-1] != idle or w[-2] != idle:
        _fail("post-frame idle must be SER=0 SRCLK=0 RCLK=0 OE_N=1")

    bits = []
    for index in range(16):
        low, high = w[2 + 2 * index], w[3 + 2 * index]
        if low & 0b10:
            _fail(f"bit {index}: SRCLK must be low before the shift edge")
        if not high & 0b10:
            _fail(f"bit {index}: missing SRCLK rising edge")
        if (low >> 2) & 1 or (high >> 2) & 1:
            _fail(f"bit {index}: RCLK must stay low during shifting")
        if not (low >> 3) & 1 or not (high >> 3) & 1:
            _fail(f"bit {index}: outputs must stay disabled during shifting")
        if (low & 1) != (high & 1):
            _fail(f"bit {index}: SER changed between setup and shift edge")
        bits.append(high & 1)

    got = 0
    for bit in bits:
        got = (got << 1) | bit
    if got != VALUE:
        _fail(f"shift payload {got:#06x} != {VALUE:#06x}")

    if (w[34] >> 1) != 0b110:
        _fail("RCLK must pulse high with SRCLK low and OE_N high")
    if (w[35] >> 1) != 0b100:
        _fail("RCLK must return low before enabling outputs")
    if (w[36] >> 1) != 0b000:
        _fail("OE_N must be enabled only after the latch, with clocks low")
    if (w[37] >> 1) != 0b100:
        _fail("outputs must be disabled again after the one-cell enable")

    return {
        "protocol": "74HC595 shift register",
        "slug": "hc595_shift_latch",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "SER", "O1": "SRCLK", "O2": "RCLK", "O3": "OE_N"},
        "framing": {
            "data_bits": 16,
            "bit_order": "MSB first",
            "shift_edge": "SRCLK rising",
            "latch": "RCLK high after the last bit",
            "enable": "OE_N low for one cell after latch",
        },
        "payload": {"shift_value": got},
        "checks": [
            "idle pre/post with outputs disabled",
            "16 low/high SRCLK pairs, RCLK low, OE_N high",
            "RCLK latch pulse after exactly 16 bits",
            "OE_N enable only after latch",
        ],
        "scope": "single-package logic-level replay; no cascaded devices, output load or 3-state bus contention",
    }
