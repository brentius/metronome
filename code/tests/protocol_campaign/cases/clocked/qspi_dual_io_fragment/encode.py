"""QSPI 1-1-2 fragment encoder (Winbond Fast Read Dual Output 0x3B).

With only four campaign symbols, keeping SCK and CS_N leaves two data lanes,
so this is a truthful 1-1-2 dual-output read fragment, not a quad-mode frame.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _single(sck, cs_n, io0, io1):
    return (sck & 1) | ((cs_n & 1) << 1) | ((io0 & 1) << 2) | ((io1 & 1) << 3)


def build_case():
    from campaign import Case

    command, address = 0x3B, 0x001234
    payload = (0xDE, 0xAD, 0xBE, 0xEF)

    words = [_single(0, 1, 1, 1), _single(0, 1, 1, 1)]
    for bit in _bits(command, 8) + _bits(address, 24) + [1] * 8:
        # IO1 is the pulled-up level of the high-Z DO lane during 1-1 mode.
        words += [_single(0, 0, bit, 1), _single(1, 0, bit, 1)]

    for byte in payload:
        octet = _bits(byte, 8)
        for index in range(0, 8, 2):
            # W25Q32 Table 2: IO0 = D6,D4,D2,D0; IO1 = D7,D5,D3,D1.
            io0, io1 = octet[index + 1], octet[index]
            words += [_single(0, 0, io0, io1), _single(1, 0, io0, io1)]

    words += [_single(0, 1, 1, 1), _single(0, 1, 1, 1)]

    return Case(
        "qspi_dual_io_fragment",
        12,
        tuple(words),
        "QSPI 1-1-2 fragment: SCK/CS_N/IO0/IO1, command 3B, address 001234, DE AD BE EF",
    )
