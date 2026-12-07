"""93C46 Microwire WRITE-frame encoder.

CS/SK/DI on O0/O1/O2; DO (O3) is released through the Case od_mask and reads
as the pulled-up high.  x16 organisation: start bit, opcode 01, 6-bit address
and 16-bit data, for 25 SK rising edges.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _w(cs, sk, di, do=1):
    return (cs & 1) | ((sk & 1) << 1) | ((di & 1) << 2) | ((do & 1) << 3)


def build_case():
    from campaign import Case

    address, data = 0x2A, 0xA55A
    sequence = [1, 0, 1] + _bits(address, 6) + _bits(data, 16)

    words = [_w(0, 0, 0), _w(0, 0, 0)]
    for bit in sequence:
        # DI is set while SK is low and sampled on the SK rising edge.
        words += [_w(1, 0, bit), _w(1, 1, bit)]
    words += [_w(0, 0, 0), _w(0, 0, 0)]

    return Case(
        "microwire_93c46_write",
        30,
        tuple(words),
        "93C46 Microwire x16 WRITE: start, opcode 01, address 2A, data A55A, DO released",
        od_mask=0b1000,
    )
