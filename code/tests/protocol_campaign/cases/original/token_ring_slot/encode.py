"""Encode a token-ring frame with per-node status nibbles on a shared line."""


def build_case():
    from campaign import Case, bits

    def symbol(data, node, slot):
        return (data & 1) | ((node & 3) << 1) | ((slot & 1) << 3)

    cells = [symbol(1, 0, 0)] * 2
    for node, value in ((1, 0x5), (2, 0xA), (3, 0x3)):
        cells += [symbol(1, node, 1)] * 2
        cells.append(symbol(0, node, 1))
        for bit in bits(value, 4):
            cells.append(symbol(bit, node, 1))
        cells.append(symbol(sum(bits(value, 4)) & 1, node, 1))
        cells.append(symbol(1, node, 1))
        cells += [symbol(1, 0, 0)] * 2
    return Case(
        "token_ring_slot",
        12,
        tuple(cells),
        "Token ring: node 1,2,3 each own a slot and send a nibble with even parity on a shared line",
        od_mask=0b0001,
    )
