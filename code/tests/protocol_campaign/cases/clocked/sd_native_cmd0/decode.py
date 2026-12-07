"""Independent SD native CMD0 cell-grid decoder."""

N_CELLS = 100
PERIOD = 75
NEGATIVE_CONTROL = (7, 0b0010)


def _fail(message):
    raise AssertionError(message)


def _value(bits):
    value = 0
    for bit in bits:
        value = (value << 1) | bit
    return value


def _crc7(bits):
    crc = 0
    for bit in bits:
        feedback = ((crc >> 6) & 1) ^ bit
        crc = (crc << 1) & 0x7F
        if feedback:
            crc ^= 0x09
    return crc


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

    idle = 0b10
    if w[0] != idle or w[1] != idle:
        _fail("pre-frame idle must be CLK=0 CMD=1")
    if w[-1] != idle or w[-2] != idle:
        _fail("post-frame idle must be CLK=0 CMD=1")

    frame = w[2:98]
    bits = []
    for index in range(48):
        low, high = frame[2 * index], frame[2 * index + 1]
        if low & 1:
            _fail(f"bit {index}: CLK must be low before the sample edge")
        if not high & 1:
            _fail(f"bit {index}: missing CLK rising edge")
        if ((low >> 1) & 1) != ((high >> 1) & 1):
            _fail(f"bit {index}: CMD changed inside one CLK period")
        bits.append((high >> 1) & 1)

    if bits[0] != 0:
        _fail("SD start bit must be 0")
    if bits[1] != 1:
        _fail("SD transmission bit must be 1")
    index = _value(bits[2:8])
    argument = _value(bits[8:40])
    received_crc = _value(bits[40:47])
    end_bit = bits[47]
    calculated_crc = _crc7(bits[0:40])
    if index != 0:
        _fail(f"command index {index} != 0 (CMD0)")
    if argument != 0:
        _fail(f"CMD0 argument {argument:#010x} != 0")
    if received_crc != calculated_crc:
        _fail(f"CRC7 {received_crc:#04x} != calculated {calculated_crc:#04x}")
    if end_bit != 1:
        _fail("SD end bit must be 1")

    return {
        "protocol": "SD native command (CMD0)",
        "slug": "sd_native_cmd0",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "CLK", "O1": "CMD"},
        "framing": {
            "frame_bits": 48,
            "start_bit": 0,
            "transmission_bit": 1,
            "command_index": index,
            "argument_bits": 32,
            "crc_bits": 7,
            "end_bit": end_bit,
            "crc_polynomial": "0x09 (x^7 + x^3 + 1), init 0",
            "sample_edge": "CLK rising",
            "clock": "400 kHz (75-cycle cells at 60 MHz)",
        },
        "payload": {"command": "CMD0", "argument": argument, "crc7": received_crc},
        "checks": [
            "idle CMD high pre/post",
            "48 low/high CLK pairs",
            "start/transmission bits, CMD0 index and zero argument",
            "CRC7 and end bit",
        ],
        "scope": "bounded host command frame replay; no card response, initialization state machine or data transfer",
    }
