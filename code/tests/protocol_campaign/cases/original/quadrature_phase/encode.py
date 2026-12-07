"""Encode a two-wire quadrature phase-rotation symbol stream."""


def build_case():
    from campaign import Case, bits

    order = (0b00, 0b01, 0b11, 0b10)

    def step(state, direction):
        return order[(order.index(state) + direction) % 4]

    cells = [0b00, 0b00]
    state = 0b00
    for _ in range(3):  # forward-only phase-lock marker
        state = step(state, 1)
        cells.append(state)
    for bit in bits(0xA5, 8):
        state = step(state, 1 if bit else -1)
        cells.append(state)
    cells.append(state)  # hold the final phase for one beat
    return Case(
        "quadrature_phase",
        12,
        tuple(cells),
        "Two-wire Gray phase rotation: forward steps are 1, reverse steps are 0",
    )
