"""Independent MIPI RFFE register-write cell-grid decoder."""

N_CELLS = 52
PERIOD = 20
SLAVE_ADDRESS = 0x3
COMMAND = 0x5A
REGISTER_ADDRESS = 0x1A
DATA = 0x5A
NEGATIVE_CONTROL = (31, 0b0010)


def _fail(message):
    raise AssertionError(message)


def _value(bits):
    value = 0
    for bit in bits:
        value = (value << 1) | bit
    return value


def _odd(bits):
    return sum(bits) & 1 == 1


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
        _fail("pre-frame bus idle must be SCLK=0 SDATA=0")
    if w[-1] != 0 or w[-2] != 0:
        _fail("post-frame bus idle must be SCLK=0 SDATA=0")

    if w[2] != 0b10 or w[3] != 0:
        _fail("SSC must be SDATA high then low with SCLK held low")

    frame = w[4:48]
    bits = []
    for index in range(22):
        low, high = frame[2 * index], frame[2 * index + 1]
        if low & 1:
            _fail(f"bit {index}: SCLK must be low in the setup cell")
        if not high & 1:
            _fail(f"bit {index}: missing SCLK rising sample edge")
        if ((low >> 1) & 1) != ((high >> 1) & 1):
            _fail(f"bit {index}: SDATA changed inside one SCLK period")
        bits.append((high >> 1) & 1)

    sa_bits = bits[0:4]
    command_bits = bits[4:12]
    command_parity = bits[12]
    data_bits = bits[13:21]
    data_parity = bits[21]

    sa = _value(sa_bits)
    command = _value(command_bits)
    data = _value(data_bits)
    if sa != SLAVE_ADDRESS:
        _fail(f"slave address {sa:#x} != {SLAVE_ADDRESS:#x}")
    if not _odd(sa_bits + command_bits + [command_parity]):
        _fail("command frame parity is not odd")
    if command >> 5 != 0b010:
        _fail("command frame is not a register-write command")
    if command & 0x1F != REGISTER_ADDRESS:
        _fail(f"register address {command & 0x1F:#04x} != {REGISTER_ADDRESS:#04x}")
    if not _odd(data_bits + [data_parity]):
        _fail("data frame parity is not odd")
    if command != COMMAND:
        _fail(f"command byte {command:#04x} != {COMMAND:#04x}")
    if data != DATA:
        _fail(f"data byte {data:#04x} != {DATA:#04x}")

    if w[48] != 0 or w[49] != 1:
        _fail("bus park must be one SCLK cycle with SDATA held low")

    return {
        "protocol": "MIPI RFFE register write",
        "slug": "mipi_rffe_register_write",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "SCLK", "O1": "SDATA"},
        "framing": {
            "ssc": "SDATA 1 then 0 with SCLK low",
            "command_frame_bits": 13,
            "data_frame_bits": 9,
            "parity": "odd per frame",
            "bus_park_cycles": 1,
            "sample_edge": "SCLK rising",
        },
        "payload": {"slave_address": sa, "command": command, "register": REGISTER_ADDRESS, "data": data},
        "checks": [
            "idle low pre/post and SSC shape",
            "22 SCLK pairs",
            "odd parity on command and data frames",
            "register-write command prefix, address and data",
            "bus-park cycle",
        ],
        "scope": "bounded register-write logic-level replay; no read turnaround, triggers, VIO levels or RF endpoint",
    }
