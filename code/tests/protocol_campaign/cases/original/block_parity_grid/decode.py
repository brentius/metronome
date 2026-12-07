"""Verify a two-dimensional parity block and recover its payload."""

NEGATIVE_CONTROL = (3, 0x1)


def decode(words):
    assert len(words) == 30, f"expected 30 cells, got {len(words)}"
    assert words[0] == 0 and words[1] == 0, "missing two-cell idle"
    assert words[2] == 1, "missing start bit"
    block = words[3:28]
    assert len(block) == 25, "truncated parity block"
    data = block[:16]
    rows = block[16:20]
    columns = block[20:24]
    overall = block[24]
    for row in range(4):
        total = sum(data[row * 4:(row + 1) * 4]) + rows[row]
        assert total % 2 == 0, f"row {row} parity error"
    for column in range(4):
        total = sum(data[row * 4 + column] for row in range(4)) + columns[column]
        assert total % 2 == 0, f"column {column} parity error"
    assert (sum(block[:24]) + overall) % 2 == 0, "overall parity error"
    assert words[28:] == [0, 0], "missing trailing idle"
    payload = bytes(
        sum(data[base + offset] << (7 - offset) for offset in range(8))
        for base in (0, 8)
    )
    assert payload == bytes.fromhex("b73d"), f"payload {payload.hex()} mismatch"
    return {
        "slug": "block_parity_grid",
        "rows": 4,
        "columns": 4,
        "payload_hex": payload.hex(),
        "check": "2d-even-parity",
    }
