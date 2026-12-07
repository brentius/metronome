"""Encode an original open-drain credit and retry exchange."""


def build_case():
    from campaign import Case, bits

    cells = [3, 3]
    for reply_width, gap in ((1, 3), (2, 2)):
        first, second = bits(2, 2)
        cells.extend([2] * (1 + first) + [3] + [2] * (1 + second) + [3, 3])
        cells.extend([1] * reply_width + [3] * gap)
    return Case("credit_pulse", 48, tuple(cells), "Open-drain request, credit denial, retry and grant", od_mask=3)
