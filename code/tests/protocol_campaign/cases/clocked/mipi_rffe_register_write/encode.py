"""MIPI RFFE register-write command-sequence encoder.

SCLK on O0, SDATA on O1, both idle low.  SSC is one bit-time high followed by
one low, all with SCLK low.  Then a 13-bit command frame (SA=3, register-write
command for address 0x1A, odd parity) and a 9-bit data frame (0x5A, odd
parity), followed by one bus-park clock with SDATA held low.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _parity(bits):
    return 1 ^ (sum(bits) & 1)


def _w(sclk, sdata):
    return (sclk & 1) | ((sdata & 1) << 1)


def build_case():
    from campaign import Case

    slave_address = 0x3
    command = 0x5A           # 010 + A[4:0]=11010 (register 0x1A write)
    data = 0x5A
    sa_bits = _bits(slave_address, 4)
    command_bits = _bits(command, 8)
    data_bits = _bits(data, 8)
    sequence = sa_bits + command_bits + [_parity(sa_bits + command_bits)]
    sequence += data_bits + [_parity(data_bits)]

    words = [_w(0, 0), _w(0, 0)]
    words += [_w(0, 1), _w(0, 0)]           # SSC
    for bit in sequence:
        words += [_w(0, bit), _w(1, bit)]
    words += [_w(0, 0), _w(1, 0)]           # bus park cycle
    words += [_w(0, 0), _w(0, 0)]

    return Case(
        "mipi_rffe_register_write",
        20,
        tuple(words),
        "MIPI RFFE register write: SSC, SA=3, address 1A, data 5A, odd parity, bus park",
    )
