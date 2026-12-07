"""Independent decoder for the bounded DALI forward frame.

Checks bi-phase pairs, the idle stop bits, then the start, address and data
bytes. No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (6, 0b0001)

ADDRESS = 0x82
DATA = 0xFE


def decode(words):
    assert len(words) == 40, f"DALI length {len(words)} != 40 cells"
    assert all((w & 0b1110) == 0 for w in words), "DALI uses only O0"

    line = [w & 1 for w in words]
    assert line[:2] == [1, 1], "DALI must idle high before start bit"
    bits = []
    for pos in range(2, 36, 2):
        assert line[pos] != line[pos + 1], (
            f"DALI Manchester pair at cell {pos} has no mid-bit transition"
        )
        bits.append(1 if (line[pos] == 0 and line[pos + 1] == 1) else 0)

    assert line[36:40] == [1, 1, 1, 1], "DALI two stop bits must idle high"

    start = bits[0]
    address = sum(bits[1 + i] << (7 - i) for i in range(8))
    data = sum(bits[9 + i] << (7 - i) for i in range(8))
    assert start == 1, "DALI start bit must be a logical 1"
    assert address == ADDRESS, f"DALI address {address:#04x}, expected {ADDRESS:#04x}"
    assert data == DATA, f"DALI data {data:#04x}, expected {DATA:#04x}"
    assert data <= 254, "DALI direct arc power level 255 is reserved"

    return {
        "protocol": "dali_forward",
        "start": start,
        "address_hex": f"{address:02x}",
        "data_hex": f"{data:02x}",
        "stop_bits": 2,
        "scope": "forward frame waveform only; no bus voltage, backward frame or reply timing",
    }
