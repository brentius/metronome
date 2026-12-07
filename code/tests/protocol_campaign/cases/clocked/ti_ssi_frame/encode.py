"""TI synchronous serial (SSI) frame encoder.

SCLK/FS/SIMO on O0/O1/O2; SOMI (O3) is released through the Case od_mask and
reads as a pulled-up high.  One-clock FS pulse then a 16-bit MSB-first word.
"""


def _bits(value, width):
    return [(value >> (width - 1 - i)) & 1 for i in range(width)]


def _w(sclk, fs, simo, somi=1):
    return (sclk & 1) | ((fs & 1) << 1) | ((simo & 1) << 2) | ((somi & 1) << 3)


def build_case():
    from campaign import Case

    value = 0xB4C1
    words = [_w(0, 0, 0), _w(0, 0, 0)]
    # FS is high for one SCLK period; the first data MSB follows on the next
    # rising edge, and each word bit is launched high then sampled low.
    words += [_w(1, 1, 0), _w(0, 0, 0)]
    for bit in _bits(value, 16):
        words += [_w(1, 0, bit), _w(0, 0, bit)]
    words += [_w(0, 0, 0), _w(0, 0, 0)]

    return Case(
        "ti_ssi_frame",
        14,
        tuple(words),
        "TI SSI 16-bit frame B4C1: one-clock FS pulse, SCLK launch-high/sample-low, SOMI released",
        od_mask=0b1000,
    )
