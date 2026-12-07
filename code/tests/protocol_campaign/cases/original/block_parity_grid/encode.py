"""Encode a 4x4 data block protected by two-dimensional even parity."""


def build_case():
    from campaign import Case, bits

    raw = [bit for byte in (0xB7, 0x3D) for bit in bits(byte, 8)]
    grid = [raw[row * 4:(row + 1) * 4] for row in range(4)]
    row_parity = [sum(grid[row]) & 1 for row in range(4)]
    column_parity = [sum(grid[row][column] for row in range(4)) & 1 for column in range(4)]
    overall = sum(raw + row_parity + column_parity) & 1
    frame = raw + row_parity + column_parity + [overall]
    cells = [0, 0, 1] + frame + [0, 0]
    return Case(
        "block_parity_grid",
        12,
        tuple(cells),
        "4x4 serial block with row parity, column parity and overall parity",
    )
