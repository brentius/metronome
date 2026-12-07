"""Independent decoder for the bounded DMX512 break + slot waveform.

Checks the minimum break and MAB, then decodes the two 8N2 bytes. No encoder
import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (40, 0b0001)

START_CODE = 0x00
SLOT = 0x7F


def decode(words):
    assert len(words) == 48, f"DMX512 length {len(words)} != 48 cells"
    assert all((w & 0b1110) == 0 for w in words), "DMX512 uses only O0"

    line = [w & 1 for w in words]
    assert line[0:23] == [0] * 23, "DMX512 break must be at least 92 us (23 cells)"
    assert line[23:26] == [1] * 3, "DMX512 mark-after-break must be at least 12 us"

    def read_byte(pos, name):
        assert line[pos] == 0, f"DMX512 {name} start bit missing at cell {pos}"
        value = 0
        for i in range(8):
            block = line[pos + 1 + i:pos + 2 + i]
            assert len(set(block)) == 1, (
                f"DMX512 {name} data bit {i} has an edge inside the bit"
            )
            value |= block[0] << i
        assert line[pos + 9:pos + 11] == [1, 1], (
            f"DMX512 {name} two stop bits missing at cell {pos + 9}"
        )
        return value

    start_code = read_byte(26, "start code")
    slot = read_byte(37, "slot")
    assert start_code == START_CODE, (
        f"DMX512 start code {start_code:#04x}, expected {START_CODE:#04x}"
    )
    assert slot == SLOT, f"DMX512 slot {slot:#04x}, expected {SLOT:#04x}"

    return {
        "protocol": "dmx512",
        "baud": 250000,
        "break_us": 92,
        "mab_us": 12,
        "start_code": start_code,
        "slot": slot,
        "scope": "break, MAB and one slot; no 512-slot universe, refresh loop or transceiver",
    }
