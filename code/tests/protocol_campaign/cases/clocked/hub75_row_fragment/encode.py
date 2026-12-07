"""HUB75 single-lane row fragment encoder.

With four campaign symbols this keeps CLK, LAT, OE_N and R1; the other five
data lanes and the A-E row address are outside the fragment.  Eight pixels
are shifted on R1, latched while blanked, then OE is enabled for one cell.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _w(clk, lat, oe_n, r1):
    return (clk & 1) | ((lat & 1) << 1) | ((oe_n & 1) << 2) | ((r1 & 1) << 3)


def build_case():
    from campaign import Case

    row = 0xA5
    words = [_w(0, 0, 1, 0), _w(0, 0, 1, 0)]
    for bit in _bits(row, 8):
        # Data changes while CLK is low and is sampled on the rising edge.
        words += [_w(0, 0, 1, bit), _w(1, 0, 1, bit)]
    # Latch pulse with OE still blanked, then enable for one cell.
    words += [_w(0, 1, 1, 1), _w(0, 0, 1, 1)]
    words += [_w(0, 0, 0, 1), _w(0, 0, 1, 1)]
    words += [_w(0, 0, 1, 0), _w(0, 0, 1, 0)]

    return Case(
        "hub75_row_fragment",
        14,
        tuple(words),
        "HUB75 single-lane row fragment: CLK/LAT/OE_N/R1, eight pixels A5, blanked latch, one-cell enable",
    )
