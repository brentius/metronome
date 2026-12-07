"""Decode strobed Gray-coded telemetry and validate single-lane steps."""

NEGATIVE_CONTROL = (4, 0x2)


def _gray_to_binary(code):
    value = 0
    while code:
        value ^= code
        code >>= 1
    return value


def decode(words):
    assert len(words) == 20, f"expected 20 cells, got {len(words)}"
    assert words[0] == 0 and words[1] == 0, "missing two-cell idle"
    values = []
    previous = None
    index = 2
    for sample in range(8):
        valid, hold = words[index], words[index + 1]
        index += 2
        assert (valid >> 3) & 1 == 1, f"sample {sample} strobe missing"
        assert (hold >> 3) & 1 == 0, f"sample {sample} hold strobe set"
        code_valid = valid & 0b111
        code_hold = hold & 0b111
        assert code_valid == code_hold, f"sample {sample} data moved during hold"
        if previous is not None:
            changed = bin(previous ^ code_valid).count("1")
            assert changed == 1, f"sample {sample} changed {changed} lanes, expected one"
        values.append(_gray_to_binary(code_valid))
        previous = code_valid
    assert words[18:] == [0, 0], "missing trailing idle"
    assert values == [0, 1, 2, 3, 4, 5, 4, 3], f"telemetry sequence {values}"
    return {
        "slug": "gray_telemetry",
        "values": values,
        "samples": len(values),
        "coding": "3-bit-gray-with-strobe",
    }
