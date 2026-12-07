"""Decode quaternary pulse positions and reassemble a byte."""

NEGATIVE_CONTROL = (14, 0x1)


def decode(words):
    assert len(words) == 44, f"expected 44 cells, got {len(words)}"
    assert words[0] == 0 and words[1] == 0, "missing two-cell idle"
    index = 2
    sync = words[index:index + 8]
    assert len(sync) == 8, "truncated sync symbol"
    pulses = [slot for slot, value in enumerate(sync) if value]
    assert pulses == [1, 5], f"dual-pulse sync symbol is {pulses}"
    index += 8
    groups = []
    for _ in range(4):
        symbol = words[index:index + 8]
        assert len(symbol) == 8, "truncated data symbol"
        pulses = [slot for slot, value in enumerate(symbol) if value]
        assert len(pulses) == 1, f"symbol has {len(pulses)} pulses, expected one"
        slot = pulses[0]
        assert slot % 2 == 0, f"data pulse in odd slot {slot}"
        groups.append(slot // 2)
        index += 8
    assert words[index:] == [0, 0], "missing trailing idle"
    value = 0
    for group in groups:
        value = (value << 2) | group
    assert value == 0x9B, f"ppm byte {value:#x} != 0x9b"
    return {
        "slug": "ppm_quaternary",
        "groups": groups,
        "value_hex": f"{value:02x}",
        "slots_per_symbol": 4,
    }
