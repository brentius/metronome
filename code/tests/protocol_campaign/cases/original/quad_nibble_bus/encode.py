"""Encode a bounded four-lane parallel nibble bus transfer."""


def build_case():
    from campaign import Case

    payload = (0xA, 0x3, 0xC)
    parity = len(payload)
    for nibble in payload:
        parity ^= nibble
    cells = [0x0, 0x0, 0xE, len(payload), *payload, parity, 0x0, 0x0]
    return Case(
        "quad_nibble_bus",
        12,
        tuple(cells),
        "Four-lane parallel nibble bus with 0xE sentinel, length nibble, payload and XOR parity",
    )
