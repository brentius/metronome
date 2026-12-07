"""Independent QSPI 1-1-2 cell-grid decoder.

The word pins are O0 SCK, O1 CS_N, O2 IO0, O3 IO1.  The decoder checks the
instruction/address phase on IO0, then reassembles the dual-output bytes from
alternating IO0/IO1 samples at rising SCK edges.
"""

N_CELLS = 116
PERIOD = 12
COMMAND = 0x3B
ADDRESS = 0x001234
PAYLOAD = (0xDE, 0xAD, 0xBE, 0xEF)
NEGATIVE_CONTROL = (83, 0b0100)


def _fail(message):
    raise AssertionError(message)


def _value(bits):
    value = 0
    for bit in bits:
        value = (value << 1) | bit
    return value


def _sample_pair(low, high, phase):
    if low & 1:
        _fail(f"{phase}: SCK must start low")
    if not high & 1:
        _fail(f"{phase}: missing SCK rising edge")
    if (low >> 1) & 1 or (high >> 1) & 1:
        _fail(f"{phase}: CS_N must stay asserted")
    if ((low >> 2) & 1) != ((high >> 2) & 1) or ((low >> 3) & 1) != ((high >> 3) & 1):
        _fail(f"{phase}: data lanes changed inside one SCK period")
    return high


def decode(words):
    if not isinstance(words, (list, tuple)):
        _fail("words must be a sequence")
    if len(words) != N_CELLS:
        _fail(f"expected {N_CELLS} cell words, got {len(words)}")
    for index, word in enumerate(words):
        if not isinstance(word, int) or not 0 <= word <= 0xF:
            _fail(f"cell {index}: {word!r} is not a 4-bit GPIO word")
    w = list(words)

    idle = 0b1110
    if w[0] != idle or w[1] != idle:
        _fail("pre-frame idle must be SCK=0 CS_N=1 IO0=1 IO1=1")
    if w[-1] != idle or w[-2] != idle:
        _fail("post-frame idle must be SCK=0 CS_N=1 IO0=1 IO1=1")

    frame = w[2:114]
    single = []
    for index in range(0, 80, 2):
        high = _sample_pair(frame[index], frame[index + 1], f"single bit {index // 2}")
        single.append((high >> 2) & 1)

    command = _value(single[0:8])
    address = _value(single[8:32])
    if command != COMMAND:
        _fail(f"instruction {command:#04x} != {COMMAND:#04x}")
    if address != ADDRESS:
        _fail(f"address {address:#08x} != {ADDRESS:#08x}")
    # The eight dummy clocks are protocol-defined don't-care data; only their
    # SCK/CS shape is checked above.

    payload_bits = []
    for index in range(80, 112, 2):
        high = _sample_pair(frame[index], frame[index + 1], f"dual clock {(index - 80) // 2}")
        # W25Q32 Table 2: IO0 carries D6,D4,D2,D0 and IO1 carries D7,D5,D3,D1.
        payload_bits.append((high >> 3) & 1)
        payload_bits.append((high >> 2) & 1)

    got = []
    for offset in range(0, 32, 8):
        got.append(_value(payload_bits[offset:offset + 8]))
    if tuple(got) != PAYLOAD:
        _fail(f"dual payload {[hex(v) for v in got]} != {[hex(v) for v in PAYLOAD]}")

    # IO1 must read as the pulled-up high-Z level throughout 1-1 mode.
    for index in range(0, 80, 2):
        if not (frame[index + 1] >> 3) & 1:
            _fail("IO1 must remain at the pulled-up level during 1-1 phase")

    return {
        "protocol": "QSPI 1-1-2 dual-output read fragment",
        "slug": "qspi_dual_io_fragment",
        "cells": N_CELLS,
        "period": PERIOD,
        "pins": {"O0": "SCK", "O1": "CS_N", "O2": "IO0", "O3": "IO1"},
        "framing": {
            "mode": "SPI mode 0 (CPOL=0, CPHA=0)",
            "instruction_bits": 8,
            "address_bits": 24,
            "dummy_clocks": 8,
            "dual_data_bits": 32,
            "dual_lane_order": "IO1 gets D7,D5,D3,D1; IO0 gets D6,D4,D2,D0",
        },
        "payload": {"command": command, "address": address, "data": got},
        "checks": [
            "CS_N asserted for the whole transfer",
            "56 rising SCK edges",
            "instruction and 24-bit address",
            "alternating dual-lane data and pulled-up IO1 in 1-1 phase",
        ],
        "scope": "bounded 1-1-2 logic-level fragment; full quad mode needs six signals and is not claimed",
    }
