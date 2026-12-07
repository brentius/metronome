"""Encode a command with a target ACK/NACK slot and one retry."""


def build_case():
    from campaign import Case, bits

    def symbol(data, clock, owner):
        return (data & 1) | ((clock & 1) << 1) | ((owner & 1) << 2)

    idle = symbol(1, 1, 1)

    def transaction(value, nack):
        cells = [symbol(0, 1, 1)]
        for bit in bits(value, 8):
            cells.append(symbol(bit, 0, 1))
            cells.append(symbol(bit, 1, 1))
        cells.append(symbol(0, 1, 0))
        cells.append(symbol(1 if nack else 0, 1, 0))
        cells.append(idle)
        return cells

    cells = [idle, idle] + transaction(0xC3, True) + transaction(0xC3, False) + [idle, idle]
    return Case(
        "ack_nack_window",
        12,
        tuple(cells),
        "Command C3 with target response slots: NACK then retry ACK on an open-drain data line",
        od_mask=0b001,
    )
