"""I2S (Philips) bounded stereo frame encoder.

One 16-bit left and one 16-bit right word, BCLK/WS/SD on O0/O1/O2.  A leading
dummy bit carries the WS transition that precedes the left MSB, so the
one-BCLK WS-to-MSB delay is visible inside the capture window.
"""


def _w(bclk, ws, sd):
    return (bclk & 1) | ((ws & 1) << 1) | ((sd & 1) << 2)


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def build_case():
    from campaign import Case

    left, right = 0x1234, 0xABCD
    # Pair 0 is the dummy bit before the left word.  Left LSB (pair 16) and
    # right LSB (pair 32) carry the early WS transition for the next word.
    frame = [(0, 0)]
    frame += [(1 if index == 15 else 0, bit) for index, bit in enumerate(_bits(left, 16))]
    frame += [(0 if index == 15 else 1, bit) for index, bit in enumerate(_bits(right, 16))]

    words = [_w(0, 1, 0), _w(0, 1, 0)]
    for ws, data in frame:
        words += [_w(0, ws, data), _w(1, ws, data)]
    words += [_w(0, 0, 0), _w(0, 0, 0)]

    return Case(
        "i2s_philips",
        20,
        tuple(words),
        "I2S Philips 16-bit stereo frame, BCLK/WS/SD, one-bit WS-to-MSB delay",
    )
