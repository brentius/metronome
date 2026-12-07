"""SSI absolute-encoder frame encoder.

CLK on O0, DATA on O1.  Both idle high; the first falling edge latches the
encoder value, then a 25-bit frame (one 0 start bit plus 24 position bits) is
launched on rising edges and sampled on the following falling edges.  The
last rising edge drives the end-of-transmission 0 marker.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _w(clk, data):
    return (clk & 1) | ((data & 1) << 1)


def build_case():
    from campaign import Case

    start, position = 0, 0x00A5C3
    launched = [start] + _bits(position, 24)

    words = [_w(1, 1), _w(1, 1)]
    for cycle in range(26):
        low_data = 1 if cycle == 0 else launched[cycle - 1]
        high_data = launched[cycle] if cycle < 25 else 0
        words += [_w(0, low_data), _w(1, high_data)]
    # Post: data low for the encoder pause, then high idle.
    words += [_w(1, 0), _w(1, 1)]

    return Case(
        "ssi_absolute_encoder",
        16,
        tuple(words),
        "SSI absolute encoder 25-bit frame: 0 start + position A5C3, end marker, idle-high clock/data",
    )
