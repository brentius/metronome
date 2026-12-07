"""Independent decoder for the bounded MDIO clause 22 read frame.

Recovers MDIO on rising MDC edges, checks the clock shape, frame fields, the
turnaround and the data value. No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (121, 0b0010)

PHY = 5
REGISTER = 2
DATA = 0xBEEF


def decode(words):
    assert len(words) == 128, f"MDIO length {len(words)} != 128 cells"
    assert all((w & 0b1100) == 0 for w in words), "MDIO uses only O0/O1"

    bits = []
    for i in range(64):
        low, high = words[2 * i], words[2 * i + 1]
        assert (low & 1) == 0 and (high & 1) == 1, f"MDC edge missing at bit {i}"
        mdio_low = (low >> 1) & 1
        mdio_high = (high >> 1) & 1
        assert mdio_low == mdio_high, f"MDIO changed during MDC high at bit {i}"
        bits.append(mdio_high)

    assert bits[0:32] == [1] * 32, "MDIO preamble must be 32 ones"
    assert bits[32:34] == [0, 1], "MDIO start-of-frame must be 01"
    assert bits[34:36] == [1, 0], "MDIO opcode must be 10 (read)"
    phy = sum(bits[36 + i] << (4 - i) for i in range(5))
    register = sum(bits[41 + i] << (4 - i) for i in range(5))
    assert bits[46:48] == [1, 0], "MDIO read turnaround must be released then 0"
    data = sum(bits[48 + i] << (15 - i) for i in range(16))

    assert phy == PHY, f"MDIO PHY address {phy}, expected {PHY}"
    assert register == REGISTER, f"MDIO register {register}, expected {REGISTER}"
    assert data == DATA, f"MDIO data {data:#06x}, expected {DATA:#06x}"

    return {
        "protocol": "mdio_c22",
        "mdc_hz": 2500000,
        "opcode": "read",
        "phy": phy,
        "register": register,
        "data_hex": f"{data:04x}",
        "scope": "one clause 22 read frame; no clause 45, preamble suppression, PHY model or electrical levels",
    }
