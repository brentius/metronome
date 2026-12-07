"""SD native CMD0 command-frame encoder.

CLK on O0, CMD on O1.  The 48-bit frame is start 0, transmission 1, command
index 0, 32-bit zero argument, CRC7 and end bit 1; 0x40 00 00 00 00 95.
The cell rate is 400 kHz, the SD identification-phase clock.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _crc7(bits):
    crc = 0
    for bit in bits:
        feedback = ((crc >> 6) & 1) ^ bit
        crc = (crc << 1) & 0x7F
        if feedback:
            crc ^= 0x09
    return crc


def _w(clk, cmd):
    return (clk & 1) | ((cmd & 1) << 1)


def build_case():
    from campaign import Case

    header = [0, 1] + _bits(0, 6) + _bits(0, 32)
    crc = _crc7(header)
    frame = header + _bits(crc, 7) + [1]
    assert len(frame) == 48

    words = [_w(0, 1), _w(0, 1)]
    for bit in frame:
        # CMD changes while CLK is low and is sampled on the rising edge.
        words += [_w(0, bit), _w(1, bit)]
    words += [_w(0, 1), _w(0, 1)]

    return Case(
        "sd_native_cmd0",
        75,
        tuple(words),
        "SD native CMD0: 40 00 00 00 00 95 on CMD/CLK at 400 kHz, CRC7 and end bit",
    )
