"""Independent 93C46 Microwire WRITE-frame cell-grid decoder."""

N_CELLS = 54
PERIOD = 30
ADDRESS = 0x2A
DATA = 0xA55A
NEGATIVE_CONTROL = (23, 0b0100)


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

    if any(not (word >> 3) & 1 for word in w):
        _fail("DO must read as the released pulled-up level")

    idle = 0b1000
    if w[0] != idle or w[1] != idle:
        _fail("pre-frame idle must be CS=0 SK=0 DI=0 DO=1")
    if w[-1] != idle or w[-2] != idle:
        _fail("post-frame idle must be CS=0 SK=0 DI=0 DO=1")

    frame = w[2:52]
    bits = []
    for pair in range(25):
        low, high = frame[2 * pair], frame[2 * pair + 1]
        if (low & 1) != 1 or (high & 1) != 1:
            _fail(f"bit {pair}: CS must stay high for the whole frame")
        if low & 0b10:
            _fail(f"bit {pair}: SK must be low in the setup cell")
        if not high & 0b10:
            _fail(f"bit {pair}: missing SK rising edge")
        if not (low >> 3) & 1 or not (high >> 3) & 1:
            _fail(f"bit {pair}: DO must read as the released pulled-up level")
        if ((low >> 2) & 1) != ((high >> 2) & 1):
            _fail(f"bit {pair}: DI changed between setup and sample")
        bits.append((high >> 2) & 1)

    if bits[0] != 1:
        _fail("Microwire start bit must be 1")
    opcode = _value(bits[1:3])
    if opcode != 0b01:
        _fail(f"opcode {opcode:02b} != 01 (WRITE)")
    address = _value(bits[3:9])
    data = _value(bits[9:25])
    if address != ADDRESS:
        _fail(f"address {address:#04x} != {ADDRESS:#04x}")
    if data != DATA:
        _fail(f"data {data:#06x} != {DATA:#06x}")

    return {
        "protocol": "Microwire 93C46 (x16 WRITE)",
        "slug": "microwire_93c46_write",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "CS", "O1": "SK", "O2": "DI", "O3": "DO (released)"},
        "framing": {
            "organisation": "x16 (ORG=1)",
            "start_bit": bits[0],
            "opcode": "01 (WRITE)",
            "address_bits": 6,
            "data_bits": 16,
            "clock_edges": 25,
            "sample_edge": "SK rising",
        },
        "payload": {"address": address, "data": data, "do": "released"},
        "checks": [
            "CS high for the full frame and low at pre/post",
            "25 setup/rising SK pairs",
            "start bit, WRITE opcode, address and data",
            "DO released high through od_mask",
        ],
        "scope": "bounded host-to-EEPROM WRITE frame; no erase, write-enable, ready/busy or read response",
    }
