"""Encode a Gray-coded counter telemetry stream with a per-sample strobe."""


def build_case():
    from campaign import Case

    values = (0, 1, 2, 3, 4, 5, 4, 3)

    def gray(value):
        return value ^ (value >> 1)

    cells = [0, 0]
    for value in values:
        code = gray(value)
        cells.append(code | 0b1000)  # strobe high: sample valid
        cells.append(code)           # strobe low: hold
    cells += [0, 0]
    return Case(
        "gray_telemetry",
        12,
        tuple(cells),
        "Three-bit Gray-coded counter with a strobe cell and a hold cell per sample",
    )
