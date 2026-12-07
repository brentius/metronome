"""Encode quaternary pulse-position modulation with a dual-pulse sync symbol."""


def build_case():
    from campaign import Case

    def symbol(slot):
        cells = [0] * 8
        cells[slot] = 1
        return cells

    sync = [0] * 8
    sync[1] = 1
    sync[5] = 1
    cells = [0, 0] + sync
    for value in (2, 1, 2, 3):  # byte 0x9B in two-bit groups, MSB pair first
        cells += symbol(2 * value)
    cells += [0, 0]
    return Case(
        "ppm_quaternary",
        12,
        tuple(cells),
        "Pulse-position modulation: one pulse in an even slot per 8-cell symbol, dual-pulse sync",
    )
