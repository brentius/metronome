"""Decode a token-ring trace: token order, per-slot nibbles and parity."""

NEGATIVE_CONTROL = (13, 0x2)


def decode(words):
    assert len(words) == 35, f"expected 35 cells, got {len(words)}"
    data = [word & 1 for word in words]
    node = [(word >> 1) & 3 for word in words]
    slot = [(word >> 3) & 1 for word in words]
    assert words[0] == 1 and words[1] == 1, "missing bus idle"
    index = 2
    tokens = []
    for expected in (1, 2, 3):
        assert slot[index] == 1 and slot[index + 1] == 1, "token window not marked"
        assert node[index] == expected and node[index + 1] == expected, (
            f"token {node[index]} at slot {expected}")
        assert data[index] == 1 and data[index + 1] == 1, "token window must be quiet"
        index += 2
        assert slot[index] == 1 and node[index] == expected and data[index] == 0, (
            f"node {expected} slot start missing")
        index += 1
        payload = []
        for _ in range(4):
            assert slot[index] == 1 and node[index] == expected, "data bit outside its slot"
            payload.append(data[index])
            index += 1
        parity = data[index]
        assert slot[index] == 1 and node[index] == expected, "parity cell outside its slot"
        index += 1
        assert data[index] == 1, f"node {expected} stop cell missing"
        index += 1
        value = 0
        for bit in payload:
            value = (value << 1) | bit
        assert parity == (sum(payload) & 1), f"node {expected} parity error"
        tokens.append((expected, value))
        assert data[index] == 1 and data[index + 1] == 1, "inter-slot idle data missing"
        assert node[index] == 0 and node[index + 1] == 0, "inter-slot node id must clear"
        assert slot[index] == 0 and slot[index + 1] == 0, "inter-slot marker must clear"
        index += 2
    assert index == 35, f"trailing cells after ring: {35 - index}"
    assert tokens == [(1, 0x5), (2, 0xA), (3, 0x3)], f"ring payloads {tokens}"
    return {
        "slug": "token_ring_slot",
        "ring_order": [node for node, _ in tokens],
        "nibbles_hex": [f"{value:x}" for _, value in tokens],
        "slots": 3,
        "owning_line": "O0 shared open-drain data",
    }
