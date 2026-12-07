"""Independent I2S (Philips) cell-grid decoder.

`words` is the captured GPIO word for each programmed cell, in order
(bit 0 = O0 BCLK, bit 1 = O1 WS, bit 2 = O2 SD).  The decoder never imports
the encoder or the chip model.
"""

N_CELLS = 70
PERIOD = 20
LEFT = 0x1234
RIGHT = 0xABCD
NEGATIVE_CONTROL = (5, 0b0100)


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

    if any(word & 0b1000 for word in w):
        _fail("O3 is unused and must stay 0")

    if w[0] != 0b0010 or w[1] != 0b0010:
        _fail("pre-frame idle must be BCLK=0 WS=1 SD=0")

    frame = w[2:68]
    bits, ws = [], []
    for pair in range(33):
        low, high = frame[2 * pair], frame[2 * pair + 1]
        if low & 1:
            _fail(f"pair {pair}: BCLK must start low")
        if not high & 1:
            _fail(f"pair {pair}: BCLK must have a rising sampling edge")
        if ((low >> 1) & 1) != ((high >> 1) & 1):
            _fail(f"pair {pair}: WS changed inside a BCLK period")
        if ((low >> 2) & 1) != ((high >> 2) & 1):
            _fail(f"pair {pair}: SD changed inside a BCLK period")
        bits.append((high >> 2) & 1)
        ws.append((high >> 1) & 1)

    expected_ws = [0] * 16 + [1] * 16 + [0]
    if ws != expected_ws:
        _fail(f"WS shape {ws} does not match one-bit-delay I2S framing")

    left = _value(bits[1:17])
    right = _value(bits[17:33])
    if left != LEFT:
        _fail(f"left payload {left:#06x} != {LEFT:#06x}")
    if right != RIGHT:
        _fail(f"right payload {right:#06x} != {RIGHT:#06x}")

    if w[68] != 0 or w[69] != 0:
        _fail("post-frame cells must be BCLK=0 WS=0 SD=0")

    return {
        "protocol": "I2S (Philips)",
        "slug": "i2s_philips",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "BCLK", "O1": "WS", "O2": "SD", "O3": "unused"},
        "framing": {
            "bits_per_channel": 16,
            "bclk_cycles": 33,
            "ws_rule": "WS changes one BCLK before the next MSB",
            "sample_edge": "BCLK rising",
        },
        "payload": {"left": left, "right": right},
        "checks": [
            "pre/post idle levels",
            "33 low/high BCLK cell pairs",
            "WS one-bit early transition",
            "left/right 16-bit payloads",
        ],
        "scope": "bounded logic-level stereo frame replay; no codec, audio clock recovery or full endpoint",
    }
