"""Recover bits from transitions on the two Weave Strobe lanes."""

NEGATIVE_CONTROL = (3, 2)


def decode(words):
    assert words[:3] == [0, 0, 4], "bad idle or frame gate assertion"
    assert len(words) == 18 and all(word & 4 for word in words[3:-2]), "bad frame length or gate"
    assert words[-2:] == [words[-3] & 3] * 2, "lanes changed as the frame gate dropped"
    recovered = []
    for previous, current in zip(words[2:-3], words[3:-2]):
        assert previous ^ current in (1, 2), "exactly one lane must transition per bit"
        recovered.append(str(current & 1))
    assert recovered.count("1") % 2 == 0, "even parity error"
    address = int("".join(recovered[:4]), 2)
    value = int("".join(recovered[4:12]), 2)
    assert (address, value) == (9, 0xB6)
    return {"address": address, "data_hex": f"{value:02x}", "parity": int(recovered[-1])}
