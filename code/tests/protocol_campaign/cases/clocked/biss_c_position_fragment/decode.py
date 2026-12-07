"""Independent BiSS-C encoder-response cell-grid decoder."""

N_CELLS = 76
PERIOD = 12
POSITION = 0x00A5C3
NEGATIVE_CONTROL = (11, 0b0010)


def _fail(message):
    raise AssertionError(message)


def _crc6(bits):
    crc = 0
    for bit in bits:
        feedback = ((crc >> 5) & 1) ^ bit
        crc = (crc << 1) & 0x3F
        if feedback:
            crc ^= 0x43
    return crc ^ 0x3F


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

    idle = 0b11
    if w[0] != idle or w[1] != idle:
        _fail("pre-frame idle must be MA=1 SLO=1")
    if w[-1] != idle or w[-2] != idle:
        _fail("post-frame idle must be MA=1 SLO=1")

    frame = w[2:74]
    slo = []
    for cycle in range(36):
        low, high = frame[2 * cycle], frame[2 * cycle + 1]
        if low & 1:
            _fail(f"clock {cycle}: MA must be low at the start of the period")
        if not high & 1:
            _fail(f"clock {cycle}: missing MA rising edge")
        if ((low >> 1) & 1) != ((high >> 1) & 1):
            _fail(f"clock {cycle}: SLO changed inside one MA period")
        slo.append((high >> 1) & 1)

    if slo[0] != 1:
        _fail("SLO must remain high on the sync clock")
    if slo[1] != 0:
        _fail("Ack bit must be low on the second clock")
    if slo[2] != 1:
        _fail("Start bit must be high")
    if slo[3] != 0:
        _fail("the bit after Start must be 0")

    position = _value(slo[4:28])
    error, warning = slo[28], slo[29]
    received_crc = _value(slo[30:36])
    expected_crc = _crc6(slo[4:30])
    if received_crc != expected_crc:
        _fail(f"CRC-6 {received_crc:#04x} != inverted calculated {expected_crc:#04x}")
    if position != POSITION:
        _fail(f"position {position:#08x} != {POSITION:#08x}")
    if error != 0 or warning != 0:
        _fail("error/warning bits must be 0 in this vector")

    return {
        "protocol": "BiSS-C point-to-point encoder fragment",
        "slug": "biss_c_position_fragment",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "MA (clock)", "O1": "SLO (encoder data)"},
        "framing": {
            "clock_cycles": 36,
            "sync_clock": 1,
            "ack_bit": 0,
            "start_bit": 1,
            "mandatory_zero_bit": 0,
            "position_bits": 24,
            "crc_bits": 6,
            "crc_polynomial": "0x43 (x^6 + x + 1), inverted, init 0",
        },
        "payload": {"position": position, "error": error, "warning": warning, "crc6": received_crc},
        "checks": [
            "idle MA/SLO high",
            "36 MA low/high pairs",
            "sync, Ack, Start and zero-bit sequence",
            "24-bit position and inverted CRC-6",
        ],
        "scope": "bounded logic-level encoder response replay; no differential RS-485, line delay, timeout or register communication",
    }
