"""Encode a training-preamble frame with a mid-frame resynchronization marker."""


def build_case():
    from campaign import Case, bits

    train = [1, 0] * 4
    sync = [1, 1, 0, 1]  # 0xD
    payload = bits(0xA6, 8)
    resync = [1, 1, 1]
    second = bits(0x3, 4)
    cells = [0, 0] + train + sync + payload + resync + second + [0, 0]
    return Case(
        "phase_lock_preamble",
        12,
        tuple(cells),
        "Alternating training preamble, 0xD sync, payload, three-cell resync marker, second field",
    )
