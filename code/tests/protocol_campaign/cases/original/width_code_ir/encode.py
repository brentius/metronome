"""Encode a bounded pulse-width-coded infrared-style burst."""


def build_case():
    from campaign import Case, bits

    cells = [0, 0]
    cells += [1] * 4 + [0] * 2  # sync: 4-cell mark, 2-cell space
    for bit in bits(0x6C, 8):
        cells += [1] * (2 if bit else 1) + [0]
    cells += [0] * 3  # extend the final space to a 4-cell end gap
    return Case(
        "width_code_ir",
        12,
        tuple(cells),
        "Pulse-width coded burst: 4-cell sync mark, 1/2-cell data marks, even spaces",
    )
