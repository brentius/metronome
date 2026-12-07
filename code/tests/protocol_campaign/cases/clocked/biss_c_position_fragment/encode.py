"""BiSS-C point-to-point encoder-response fragment.

MA on O0, SLO on O1.  One sync clock, Ack, Start, the mandatory 0 bit, a
24-bit position, error and warning bits, then inverted CRC-6 (poly 0x43).
The campaign replays both sides of the logic-level link.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _crc6(bits):
    crc = 0
    for bit in bits:
        feedback = ((crc >> 5) & 1) ^ bit
        crc = (crc << 1) & 0x3F
        if feedback:
            crc ^= 0x43
    return crc ^ 0x3F


def _w(ma, slo):
    return (ma & 1) | ((slo & 1) << 1)


def build_case():
    from campaign import Case

    position = 0x00A5C3
    error, warning = 0, 0
    crc = _crc6(_bits(position, 24) + [error, warning])

    # clock cycle 0 is the sync clock; Ack and Start follow on later clocks.
    frame_bits = [1, 0, 1, 0] + _bits(position, 24) + [error, warning] + _bits(crc, 6)

    words = [_w(1, 1), _w(1, 1)]
    for bit in frame_bits:
        words += [_w(0, bit), _w(1, bit)]
    words += [_w(1, 1), _w(1, 1)]

    return Case(
        "biss_c_position_fragment",
        12,
        tuple(words),
        "BiSS-C encoder fragment: Ack/Start/0, 24-bit position A5C3, error/warning, inverted CRC-6",
    )
