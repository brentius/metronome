"""Recover bit phase from a training preamble, then read framed fields."""

NEGATIVE_CONTROL = (4, 0x1)


def _value(raw):
    value = 0
    for bit in raw:
        value = (value << 1) | bit
    return value


def decode(words):
    assert len(words) >= 27, f"trace too short: {len(words)}"
    assert words[0] == 0 and words[1] == 0, "missing two-beat idle"
    start = 2
    assert words[start] == 1, "training preamble must begin high"
    run = [words[start]]
    index = start + 1
    while index < len(words) and words[index] != words[index - 1]:
        run.append(words[index])
        index += 1
    assert len(run) >= 8, f"training preamble too short: {len(run)} transitions"
    assert run[:8] == [1, 0] * 4, "training preamble is not alternating"
    index = start + 8
    assert words[index:index + 4] == [1, 1, 0, 1], "sync nibble 0xD missing"
    index += 4
    payload = _value(words[index:index + 8])
    index += 8
    assert words[index:index + 3] == [1, 1, 1], "mid-frame resync marker missing"
    index += 3
    second = _value(words[index:index + 4])
    index += 4
    assert words[index:] == [0, 0], "missing trailing idle"
    assert payload == 0xA6, f"payload {payload:#x} != 0xa6"
    assert second == 0x3, f"second field {second:#x} != 0x3"
    return {
        "slug": "phase_lock_preamble",
        "training_bits": 8,
        "payload_hex": f"{payload:02x}",
        "second_field": second,
        "resync_cells": 3,
    }
