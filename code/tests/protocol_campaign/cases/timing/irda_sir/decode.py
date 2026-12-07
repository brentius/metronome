"""Independent decoder for the bounded IrDA SIR frame.

Slices the trace into 16-cell bit slots, checks that each pulse is three cells
at the slot start and that the rest of the slot is idle, then recovers the byte.
No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (1, 0b0001)

BYTE = 0x4B


def decode(words):
    assert len(words) == 160, f"IrDA length {len(words)} != 160 cells"
    assert all((w & 0b1110) == 0 for w in words), "IrDA uses only O0"

    line = [w & 1 for w in words]
    bits = []
    for slot in range(10):
        base = slot * 16
        pulse = line[base:base + 3]
        assert pulse[0] == pulse[1] == pulse[2], (
            f"IrDA pulse in slot {slot} is not three uniform cells"
        )
        assert line[base + 3:base + 16] == [0] * 13, (
            f"IrDA slot {slot} has an edge after the 3-cell pulse window"
        )
        bits.append(0 if pulse[0] else 1)

    assert bits[0] == 0, "IrDA start bit must be a logic 0 (pulse)"
    assert bits[9] == 1, "IrDA stop bit must be a logic 1 (no pulse)"
    value = sum(bits[1 + i] << i for i in range(8))
    assert value == BYTE, f"IrDA byte {value:#04x}, expected {BYTE:#04x}"

    return {
        "protocol": "irda_sir",
        "nominal_baud": 115200,
        "byte_hex": f"{value:02x}",
        "framing": "start 0, 8 data LSB first, stop 1",
        "pulse_cells": 3,
        "scope": "TX optical-pulse envelope only; no 3/16 tolerance sweep, opto-electronics or receiver",
    }
