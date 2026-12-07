"""Encode a two-wire shift transfer with deliberate clock stretching."""


def build_case():
    from campaign import Case, bits

    def symbol(clock, data, stretch):
        return (clock & 1) | ((data & 1) << 1) | ((stretch & 1) << 2)

    cells = [symbol(1, 1, 0)] * 3
    for index, bit in enumerate(bits(0x96, 8)):
        cells.append(symbol(0, bit, 0))
        if index == 3:
            cells.extend([symbol(0, bit, 1)] * 3)
        cells.append(symbol(1, bit, 0))
    cells += [symbol(1, 1, 0)] * 2
    return Case(
        "stretched_shift",
        100,
        tuple(cells),
        "Conservative two-wire shift byte with a four-cell stretched clock after bit 4",
    )
