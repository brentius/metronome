"""Encode a half-duplex single-wire exchange with explicit direction ownership."""


def build_case():
    from campaign import Case, bits

    def symbol(data, direction):
        return (data & 1) | ((direction & 1) << 1)

    def frame(value):
        raw = bits(value, 8)
        parity = sum(raw) & 1
        return [0] + raw + [parity] + [1]  # start, 8 data, even parity, stop

    cells = [symbol(1, 1)] * 4
    cells += [symbol(bit, 1) for bit in frame(0x5A)]
    cells += [symbol(1, 0)] * 2
    cells += [symbol(bit, 0) for bit in frame(0x3C)]
    cells += [symbol(1, 1)] * 2
    cells += [symbol(1, 1)] * 2
    return Case(
        "halfduplex_turnaround",
        12,
        tuple(cells),
        "Half-duplex open-drain data: host command 5A, direction turnaround, target reply 3C",
        od_mask=0b01,
    )
