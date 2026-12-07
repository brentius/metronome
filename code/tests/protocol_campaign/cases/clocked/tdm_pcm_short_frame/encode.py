"""TDM/PCM short-frame-sync encoder.

Four 8-bit slots, one BCLK-wide frame sync at slot 0, data MSB first on O2.
"""


def _w(bclk, fs, data):
    return (bclk & 1) | ((fs & 1) << 1) | ((data & 1) << 2)


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def build_case():
    from campaign import Case

    slots = (0x3C, 0x5A, 0xC3, 0x96)
    bits = [bit for slot in slots for bit in _bits(slot, 8)]

    words = [_w(0, 0, 0), _w(0, 0, 0)]
    for index, bit in enumerate(bits):
        fs = 1 if index == 0 else 0
        words += [_w(0, fs, bit), _w(1, fs, bit)]
    words += [_w(0, 0, 0), _w(0, 0, 0)]

    return Case(
        "tdm_pcm_short_frame",
        16,
        tuple(words),
        "TDM PCM short-frame sync, four 8-bit slots 3C 5A C3 96, one-bit FS",
    )
