"""74HC595 shift-and-latch encoder.

SER/SRCLK/RCLK/OE_N on O0/O1/O2/O3.  Sixteen bits are shifted MSB first,
then RCLK latches them and OE_N is asserted for one cell.  Only one package
worth of outputs is represented; no cascaded second device.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _w(ser, srclk, rclk, oe_n):
    return (ser & 1) | ((srclk & 1) << 1) | ((rclk & 1) << 2) | ((oe_n & 1) << 3)


def build_case():
    from campaign import Case

    value = 0xC3A5
    words = [_w(0, 0, 0, 1), _w(0, 0, 0, 1)]
    for bit in _bits(value, 16):
        # SER changes while SRCLK is low and is shifted on the rising edge.
        words += [_w(bit, 0, 0, 1), _w(bit, 1, 0, 1)]
    last = _bits(value, 16)[-1]
    words += [_w(last, 0, 1, 1), _w(last, 0, 0, 1)]
    words += [_w(last, 0, 0, 0), _w(last, 0, 0, 1)]
    words += [_w(0, 0, 0, 1), _w(0, 0, 0, 1)]

    return Case(
        "hc595_shift_latch",
        12,
        tuple(words),
        "74HC595 16-bit shift C3A5, RCLK latch, one-cell OE_N enable, MSB first",
    )
