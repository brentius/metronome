"""Independent TI synchronous serial (SSI) cell-grid decoder."""

N_CELLS = 38
PERIOD = 14
VALUE = 0xB4C1
NEGATIVE_CONTROL = (7, 0b0100)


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
        _fail("pre-frame idle must be SCLK=0 FS=0 SOMI=1")
    if w[-1] != idle or w[-2] != idle:
        _fail("post-frame idle must be SCLK=0 FS=0 SOMI=1")

    frame = w[2:36]
    if (frame[0] & 1) != 1 or ((frame[0] >> 1) & 1) != 1:
        _fail("FS pulse must begin with SCLK high and FS high")
    if (frame[1] & 1) != 0 or ((frame[1] >> 1) & 1) != 0:
        _fail("FS pulse must end with SCLK low and FS low")

    bits = []
    for pair in range(16):
        high = frame[2 + 2 * pair]
        low = frame[3 + 2 * pair]
        if not high & 1:
            _fail(f"bit {pair}: data must launch on a rising SCLK edge")
        if low & 1:
            _fail(f"bit {pair}: data must be sampled on a falling SCLK edge")
        if (high >> 1) & 1 or (low >> 1) & 1:
            _fail(f"bit {pair}: FS must stay low after the pulse")
        if ((high >> 2) & 1) != ((low >> 2) & 1):
            _fail(f"bit {pair}: SIMO changed between launch and sample")
        bits.append((low >> 2) & 1)

    got = 0
    for bit in bits:
        got = (got << 1) | bit
    if got != VALUE:
        _fail(f"payload {got:#06x} != {VALUE:#06x}")

    for index, word in enumerate(w):
        if not (word >> 3) & 1:
            _fail(f"cell {index}: SOMI must read as the released pulled-up level")

    return {
        "protocol": "TI synchronous serial interface (SSI)",
        "slug": "ti_ssi_frame",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "SCLK", "O1": "FS", "O2": "SIMO", "O3": "SOMI (released)"},
        "framing": {
            "data_bits": 16,
            "frame_sync": "high for one SCLK period before the MSB",
            "sample_edge": "SCLK falling",
            "bit_order": "MSB first",
        },
        "payload": {"simo": got, "somi": "released"},
        "checks": [
            "pre/post idle",
            "one-clock FS pulse",
            "16 launch-high/sample-low bit pairs",
            "SOMI released high through od_mask",
        ],
        "scope": "bounded host-to-target word replay; no SSI target, FIFO or full-duplex endpoint",
    }
