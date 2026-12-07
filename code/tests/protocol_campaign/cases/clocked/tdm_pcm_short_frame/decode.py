"""Independent TDM/PCM short-frame-sync cell-grid decoder."""

N_CELLS = 68
PERIOD = 16
SLOTS = (0x3C, 0x5A, 0xC3, 0x96)
NEGATIVE_CONTROL = (3, 0b0100)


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

    if any(word & 0b1000 for word in w):
        _fail("O3 is unused and must stay 0")

    if w[0] != 0 or w[1] != 0:
        _fail("pre-frame idle must be BCLK=0 FS=0 DATA=0")

    frame = w[2:66]
    bits = []
    for pair in range(32):
        low, high = frame[2 * pair], frame[2 * pair + 1]
        if low & 1:
            _fail(f"slot bit {pair}: BCLK must start low")
        if not high & 1:
            _fail(f"slot bit {pair}: missing BCLK rising edge")
        if ((low >> 1) & 1) != ((high >> 1) & 1):
            _fail(f"slot bit {pair}: FS changed inside a bit")
        if ((low >> 2) & 1) != ((high >> 2) & 1):
            _fail(f"slot bit {pair}: DATA changed inside a bit")
        expected_fs = 1 if pair == 0 else 0
        if ((high >> 1) & 1) != expected_fs:
            _fail(f"slot bit {pair}: FS must be high only for the first bit")
        bits.append((high >> 2) & 1)

    got = []
    for slot in range(4):
        value = 0
        for bit in bits[slot * 8:(slot + 1) * 8]:
            value = (value << 1) | bit
        got.append(value)
    if tuple(got) != SLOTS:
        _fail(f"slot payload {got} != {list(SLOTS)}")

    if w[66] != 0 or w[67] != 0:
        _fail("post-frame cells must be BCLK=0 FS=0 DATA=0")

    return {
        "protocol": "TDM PCM short frame sync",
        "slug": "tdm_pcm_short_frame",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "BCLK", "O1": "FS", "O2": "DATA", "O3": "unused"},
        "framing": {
            "slots": 4,
            "bits_per_slot": 8,
            "frame_sync": "high for one BCLK period at slot 0",
            "sample_edge": "BCLK rising",
        },
        "payload": {"slots": got},
        "checks": [
            "pre/post idle",
            "32 BCLK pairs",
            "one-bit FS width and position",
            "four 8-bit slot values",
        ],
        "scope": "bounded logic-level TDM frame replay; no multi-channel audio endpoint or clock master",
    }
