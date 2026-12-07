"""Decode a tally-delimited frame from a single wire."""

NEGATIVE_CONTROL = (2, 0x1)


def decode(words):
    assert words, "empty wire trace"
    assert len(words) >= 2 and words[0] == 0 and words[1] == 0, "missing two-cell idle"
    index = 2
    tally = 0
    while index < len(words) and words[index] == 1:
        tally += 1
        index += 1
    assert 1 <= tally <= 5, f"delimiter tally out of range: {tally}"
    assert words[index:index + 2] == [0, 0], "missing two-cell frame gap"
    index += 2
    body = words[index:index + tally * 8]
    assert len(body) == tally * 8, "truncated payload"
    index += tally * 8
    assert index < len(words), "missing parity cell"
    parity = words[index]
    index += 1
    assert words[index:] == [0, 0], "missing two-cell tail"
    expect = 0
    for bit in body:
        expect ^= bit
    assert parity == expect, f"payload parity {parity} != {expect}"
    payload = bytes(
        sum(body[base + offset] << offset for offset in range(8))
        for base in range(0, len(body), 8)
    )
    assert payload == bytes.fromhex("2f815a"), f"payload {payload.hex()} mismatch"
    return {
        "slug": "tally_delimited",
        "tally": tally,
        "payload_hex": payload.hex(),
        "parity": parity,
        "framing": "tally-delimited",
    }
