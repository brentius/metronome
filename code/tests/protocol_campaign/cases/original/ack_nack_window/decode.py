"""Decode two framed commands and their precomposed ACK/NACK responses."""

NEGATIVE_CONTROL = (20, 0x1)


def decode(words):
    assert len(words) == 44, f"expected 44 cells, got {len(words)}"
    data = [word & 1 for word in words]
    clock = [(word >> 1) & 1 for word in words]
    owner = [(word >> 2) & 1 for word in words]
    assert words[0] == 7 and words[1] == 7, "missing two-cell idle"
    index = 2
    results = []
    for _ in range(2):
        assert (data[index], clock[index], owner[index]) == (0, 1, 1), "missing start cell"
        index += 1
        payload = []
        for _ in range(8):
            assert (clock[index], owner[index]) == (0, 1), "clock low phase must be host-owned"
            low_bit = data[index]
            index += 1
            assert (clock[index], owner[index]) == (1, 1), "clock high phase must be host-owned"
            assert data[index] == low_bit, "data changed while clock was high"
            payload.append(data[index])
            index += 1
        assert owner[index] == 0 and owner[index + 1] == 0, "response slot must be marked target-owned"
        assert clock[index] == 1 and clock[index + 1] == 1, "response slot clock must stay high"
        first, second = data[index], data[index + 1]
        index += 2
        if (first, second) == (0, 0):
            response = "ACK"
        elif (first, second) == (0, 1):
            response = "NACK"
        else:
            raise AssertionError(f"illegal response pattern {first}{second}")
        assert words[index] == 7, "missing stop cell"
        index += 1
        value = 0
        for bit in payload:
            value = (value << 1) | bit
        results.append((value, response))
    assert words[index:] == [7, 7], "trailing idle missing"
    assert results == [(0xC3, "NACK"), (0xC3, "ACK")], f"transaction outcomes {results}"
    return {
        "slug": "ack_nack_window",
        "command_hex": "c3",
        "first_response": results[0][1],
        "retry_response": results[1][1],
        "cell_cycles": 12,
    }
