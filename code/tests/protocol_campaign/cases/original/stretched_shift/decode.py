"""Decode a stretched two-wire shift byte from clock edges and stretch runs."""

NEGATIVE_CONTROL = (6, 0x2)


def decode(words):
    assert len(words) == 24, f"expected 24 cells, got {len(words)}"
    clock = [word & 1 for word in words]
    data = [(word >> 1) & 1 for word in words]
    stretch = [(word >> 2) & 1 for word in words]
    assert clock[0:3] == [1, 1, 1] and data[0:3] == [1, 1, 1], "idle high missing"
    assert clock[-2:] == [1, 1], "trailing idle clock missing"
    samples = [data[index] for index in range(1, len(words))
               if clock[index] == 1 and clock[index - 1] == 0]
    assert len(samples) == 8, f"expected eight rising edges, got {len(samples)}"
    value = 0
    for bit in samples:
        value = (value << 1) | bit
    assert value == 0x96, f"shifted byte {value:#x} != 0x96"
    low_runs = []
    index = 0
    while index < len(words):
        end = index
        while end < len(words) and clock[end] == clock[index]:
            end += 1
        if clock[index] == 0:
            low_runs.append((index, end - index))
        index = end
    assert len(low_runs) == 8, f"expected eight low half-cycles, got {len(low_runs)}"
    stretched = [(start, length) for start, length in low_runs if length > 1]
    assert len(stretched) == 1, "expected exactly one stretched low phase"
    start, length = stretched[0]
    assert length == 4, f"stretched low phase is {length} cells, expected 4"
    assert stretch[start] == 0 and all(stretch[cell] == 1 for cell in range(start + 1, start + length))
    assert sum(stretch) == length - 1, "stretch indicator asserted outside the stretch window"
    assert all(data[cell] == data[start] for cell in range(start, start + length)), "data moved during stretch"
    return {
        "slug": "stretched_shift",
        "value_hex": f"{value:02x}",
        "clock_edges": len(samples),
        "stretched_low_cells": length,
        "period_cycles": 100,
    }
