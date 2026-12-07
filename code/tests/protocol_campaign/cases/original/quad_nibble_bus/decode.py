"""Read a four-lane parallel nibble-bus frame from resolved GPIO cells."""

NEGATIVE_CONTROL = (5, 0x1)


def decode(words):
    assert words, "empty wire trace"
    assert len(words) >= 5, "trace too short for a header"
    assert words[0] == 0 and words[1] == 0, "missing two-cell leading idle"
    assert words[2] == 0xE, "missing 0xE start sentinel"
    count = words[3]
    assert 1 <= count <= 0xD, f"length nibble out of range: {count}"
    total = 5 + count + 2
    assert len(words) == total, f"frame length {len(words)} != {total}"
    payload = list(words[4:4 + count])
    parity = words[4 + count]
    expect = count
    for nibble in payload:
        expect ^= nibble
    assert parity == expect, f"XOR parity {parity:#x} != {expect:#x}"
    assert words[-2:] == [0, 0], "missing two-cell trailing idle"
    assert payload == [0xA, 0x3, 0xC], f"unexpected nibble payload {payload}"
    return {
        "slug": "quad_nibble_bus",
        "lanes": 4,
        "length": count,
        "payload_hex": "".join(f"{nibble:x}" for nibble in payload),
        "parity": parity,
        "framing": "sentinel-length-payload-parity",
    }
