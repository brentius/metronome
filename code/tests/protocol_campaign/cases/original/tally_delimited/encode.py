"""Encode a self-describing frame whose delimiter length equals its payload length."""


def build_case():
    from campaign import Case, bits

    payload = (0x2F, 0x81, 0x5A)
    tally = len(payload)
    raw = [bit for byte in payload for bit in bits(byte, 8, lsb=True)]
    parity = 0
    for bit in raw:
        parity ^= bit
    cells = [0, 0] + [1] * tally + [0, 0] + raw + [parity] + [0, 0]
    return Case(
        "tally_delimited",
        12,
        tuple(cells),
        "Tally-delimited frame: a run of ones equal to the payload byte count, LSB-first bytes",
    )
