"""Decode a half-duplex exchange by segmenting on the direction pin."""

NEGATIVE_CONTROL = (6, 0x1)


def _parse(frame, label):
    assert frame[0] == 0, f"{label} start bit missing"
    assert frame[-1] == 1, f"{label} stop bit missing"
    raw = frame[1:9]
    parity = frame[9]
    assert sum(raw) % 2 == parity, f"{label} even parity error"
    value = 0
    for bit in raw:
        value = (value << 1) | bit
    return value


def decode(words):
    assert len(words) == 32, f"expected 32 cells, got {len(words)}"
    data = [word & 1 for word in words]
    direction = [(word >> 1) & 1 for word in words]
    assert direction[0:4] == [1, 1, 1, 1] and data[0:4] == [1, 1, 1, 1], "host idle missing"
    assert direction[4:15] == [1] * 11, "host segment ownership wrong"
    host = data[4:15]
    assert data[15:17] == [1, 1] and direction[15:17] == [0, 0], "first turnaround invalid"
    assert direction[17:28] == [0] * 11, "target segment ownership wrong"
    target = data[17:28]
    assert data[28:32] == [1, 1, 1, 1] and direction[28:32] == [1, 1, 1, 1], "second turnaround invalid"
    command = _parse(host, "host")
    reply = _parse(target, "target")
    assert command == 0x5A, f"host command {command:#x} != 0x5a"
    assert reply == 0x3C, f"target reply {reply:#x} != 0x3c"
    return {
        "slug": "halfduplex_turnaround",
        "command_hex": f"{command:02x}",
        "reply_hex": f"{reply:02x}",
        "turnaround_cells": 2,
        "ownership": "direction-pin-segmented",
    }
