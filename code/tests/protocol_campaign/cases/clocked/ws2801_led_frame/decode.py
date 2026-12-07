"""Independent WS2801 two-pixel cell-grid decoder."""

N_CELLS = 100
PERIOD = 12
PIXELS = ((0x12, 0x34, 0x56), (0xAB, 0xCD, 0xEF))
NEGATIVE_CONTROL = (3, 0b0010)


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

    if any(word & 0b1100 for word in w):
        _fail("O2/O3 are unused and must stay 0")

    if w[0] != 0 or w[1] != 0:
        _fail("pre-frame idle must be CLK=0 DATA=0")
    if w[-1] != 0 or w[-2] != 0:
        _fail("post-frame idle must be CLK=0 DATA=0")

    frame = w[2:98]
    bits = []
    for index in range(48):
        low, high = frame[2 * index], frame[2 * index + 1]
        if low & 1:
            _fail(f"bit {index}: CLK must be low before the sample edge")
        if not high & 1:
            _fail(f"bit {index}: missing CLK rising edge")
        if ((low >> 1) & 1) != ((high >> 1) & 1):
            _fail(f"bit {index}: DATA changed inside one CLK period")
        bits.append((high >> 1) & 1)

    got = []
    for pixel in range(2):
        channels = []
        for channel in range(3):
            value = 0
            for bit in bits[(pixel * 24 + channel * 8):(pixel * 24 + channel * 8 + 8)]:
                value = (value << 1) | bit
            channels.append(value)
        got.append(tuple(channels))
    if tuple(got) != PIXELS:
        _fail(f"pixel data {got} != {PIXELS}")

    return {
        "protocol": "WS2801 LED frame",
        "slug": "ws2801_led_frame",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "CLK", "O1": "DATA"},
        "framing": {
            "pixels": 2,
            "bits_per_pixel": 24,
            "channel_order": "R, G, B",
            "bit_order": "MSB first",
            "sample_edge": "CLK rising",
            "clock_edges": 48,
        },
        "payload": {"pixels": [list(pixel) for pixel in got]},
        "checks": [
            "idle pre/post",
            "48 low/high CLK pairs",
            "2 x 24-bit RGB payload",
        ],
        "scope": "bounded logic-level LED data replay; no internal latch timeout, PWM output or cascaded endpoint",
    }
