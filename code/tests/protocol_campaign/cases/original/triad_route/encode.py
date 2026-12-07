"""Encode a packet containing interleaved Triad Route virtual channels."""


def build_case():
    from campaign import Case

    symbols = [3]
    for channel, value in ((0, 7), (1, 1), (0, 4)):
        high, low = divmod(value, 3)
        checksum = -(channel + high + low) % 3
        symbols.extend((channel, high, low, checksum))
    symbols.append(3)
    cells = [3]
    for symbol in symbols:
        cells.extend((symbol, symbol | 4))
    cells.append(3)
    return Case("triad_route", 12, tuple(cells), "Ternary virtual-channel records on two binary lanes")
