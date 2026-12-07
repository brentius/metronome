"""Encode a Weave Strobe frame for programmable pin replay."""


def build_case():
    from campaign import Case, bits

    data = bits(9, 4) + bits(0xB6, 8)
    data.append(sum(data) % 2)
    cells = [0, 0, 4]
    state = 0
    for bit in data:
        previous_data = state & 1
        state = (state & 2) | bit
        if bit == previous_data:
            state ^= 2
        cells.append(4 | state)
    cells.extend([state, state])
    return Case("weave_strobe", 24, tuple(cells), "Data/strobe transition clock with a frame gate and even parity")
