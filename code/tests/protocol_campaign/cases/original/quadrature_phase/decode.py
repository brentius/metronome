"""Decode phase-rotation direction from a two-wire quadrature pair."""

NEGATIVE_CONTROL = (5, 0x1)

_ORDER = (0b00, 0b01, 0b11, 0b10)
_FORWARD = {(_ORDER[i], _ORDER[(i + 1) % 4]): 1 for i in range(4)}
_REVERSE = {(_ORDER[(i + 1) % 4], _ORDER[i]): 0 for i in range(4)}


def decode(words):
    assert len(words) == 14, f"expected 14 phase beats, got {len(words)}"
    assert words[0] == 0 and words[1] == 0, "missing two-beat phase idle"
    directions = []
    previous = words[1]
    for current in words[2:-1]:
        pair = (previous, current)
        if pair in _FORWARD:
            directions.append(1)
        elif pair in _REVERSE:
            directions.append(0)
        else:
            raise AssertionError(f"illegal quadrature transition {previous:#b}->{current:#b}")
        previous = current
    assert len(directions) == 11, f"expected 11 phase steps, got {len(directions)}"
    assert directions[:3] == [1, 1, 1], "missing forward-only phase-lock marker"
    assert words[-1] == words[-2], "missing final phase hold"
    raw = directions[3:]
    value = 0
    for bit in raw:
        value = (value << 1) | bit
    assert value == 0xA5, f"phase payload {value:#x} != 0xa5"
    return {
        "slug": "quadrature_phase",
        "preamble_steps": 3,
        "data_bits": len(raw),
        "value_hex": f"{value:02x}",
        "coding": "gray-phase-rotation",
    }
