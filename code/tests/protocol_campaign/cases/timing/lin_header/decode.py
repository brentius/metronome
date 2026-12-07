"""Independent decoder for the bounded LIN header.

Checks the break length, the delimiter, both 8N1 bytes and the PID parity bits.
No encoder import.
"""
from __future__ import annotations

NEGATIVE_CONTROL = (80, 0b0001)

PID = 0x6A


def _pid_ok(pid):
    ident = pid & 0x3F
    bits = [(ident >> i) & 1 for i in range(6)]
    p0 = bits[0] ^ bits[1] ^ bits[2] ^ bits[4]
    p1 = 1 ^ bits[1] ^ bits[3] ^ bits[4] ^ bits[5]
    return ((pid >> 6) & 1) == p0 and ((pid >> 7) & 1) == p1


def decode(words):
    assert len(words) == 170, f"LIN header length {len(words)} != 170 cells"
    assert all((w & 0b1110) == 0 for w in words), "LIN header uses only O0"

    line = [w & 1 for w in words]
    assert line[0:65] == [0] * 65, "LIN break must be 13 dominant bit times"
    assert line[65:70] == [1] * 5, "LIN break delimiter must be one recessive bit"

    def read_byte(pos):
        assert line[pos:pos + 5] == [0] * 5, f"LIN start bit missing at cell {pos}"
        value = 0
        for i in range(8):
            block = line[pos + 5 + 5 * i:pos + 10 + 5 * i]
            assert len(set(block)) == 1, (
                f"LIN data bit {i} has an edge inside the bit at cell {pos + 5 + 5 * i}"
            )
            value |= block[0] << i
        assert line[pos + 45:pos + 50] == [1] * 5, f"LIN stop bit missing at cell {pos + 45}"
        return value

    sync = read_byte(70)
    pid = read_byte(120)
    assert sync == 0x55, f"LIN sync {sync:#04x}, expected 0x55"
    assert pid == PID, f"LIN PID {pid:#04x}, expected {PID:#04x}"
    assert _pid_ok(pid), "LIN PID parity bits do not match the identifier"
    assert pid & 0x3F == 0x2A, "LIN identifier must be 0x2A"

    return {
        "protocol": "lin_header",
        "baud": 19200,
        "break_bits": 13,
        "sync_hex": f"{sync:02x}",
        "pid_hex": f"{pid:02x}",
        "identifier": pid & 0x3F,
        "scope": "header only; no response, checksum, frame slots or transceiver",
    }
