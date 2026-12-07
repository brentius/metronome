"""Independent decoder for the bounded RC-5 frame.

Checks that every bit has two opposite half-bits, recovers the 14-bit frame and
validates the documented header, address and command. No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (0, 0b0001)

ADDRESS = 0x05
COMMAND = 0x35


def decode(words):
    assert len(words) == 56, f"RC-5 length {len(words)} != 56 cells"
    assert all((w & 0b1110) == 0 for w in words), "RC-5 uses only O0"

    bits = []
    bit = [w & 1 for w in words]
    for pos in range(0, 56, 4):
        first = bit[pos:pos + 2]
        second = bit[pos + 2:pos + 4]
        assert first[0] == first[1], f"RC-5 first half-bit not constant at cell {pos}"
        assert second[0] == second[1], f"RC-5 second half-bit not constant at cell {pos + 2}"
        assert first[0] != second[0], f"RC-5 bit at cell {pos} is not bi-phase"
        bits.append(1 if first[0] == 0 else 0)

    start, field, toggle = bits[0], bits[1], bits[2]
    address = sum(bits[3 + i] << (4 - i) for i in range(5))
    command = sum(bits[8 + i] << (5 - i) for i in range(6))

    assert start == 1, "RC-5 start bit must be 1"
    assert field == 1, "RC-5 field bit must select the lower 0..63 command field"
    assert toggle == 0, f"RC-5 toggle {toggle}, expected 0"
    assert address == ADDRESS, f"RC-5 address {address:#04x}, expected {ADDRESS:#04x}"
    assert command == COMMAND, f"RC-5 command {command:#04x}, expected {COMMAND:#04x}"

    return {
        "protocol": "rc5",
        "start": start,
        "field": field,
        "toggle": toggle,
        "address_hex": f"{address:02x}",
        "command_hex": f"{command:02x}",
        "carrier": "not modelled; cells are the 36 kHz envelope",
        "scope": "one 14-bit frame, no repeat or receiver",
    }
