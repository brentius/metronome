"""WS2801 two-pixel encoder.

CLK on O0, DATA on O1.  Two 24-bit RGB words, MSB first, data sampled on the
CLK rising edge.  The datasheet order is R then G then B for each pixel.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _w(clk, data):
    return (clk & 1) | ((data & 1) << 1)


def build_case():
    from campaign import Case

    pixels = ((0x12, 0x34, 0x56), (0xAB, 0xCD, 0xEF))
    words = [_w(0, 0), _w(0, 0)]
    for pixel in pixels:
        for channel in pixel:
            for bit in _bits(channel, 8):
                words += [_w(0, bit), _w(1, bit)]
    words += [_w(0, 0), _w(0, 0)]

    return Case(
        "ws2801_led_frame",
        12,
        tuple(words),
        "WS2801 two-pixel 48-bit frame, RGB order, MSB first, data on CLK rising",
    )
