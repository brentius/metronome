"""Validate the Triad Route capture and demultiplex its ternary records."""

NEGATIVE_CONTROL = (4, 4)


def decode(words):
    assert words[0] == words[-1] == 3 and len(words) == 30, "bad idle or packet cell count"
    symbols = []
    for setup, sample in zip(words[1::2], words[2::2]):
        assert 0 <= setup <= 3 and sample == setup + 4, "data must hold across the sample edge"
        symbols.append(sample & 3)
    assert symbols[0] == symbols[-1] == 3 and 3 not in symbols[1:-1], "bad packet delimiters"
    channels = {0: [], 1: []}
    order = []
    for channel, high, low, check in zip(symbols[1::4], symbols[2::4], symbols[3::4], symbols[4::4]):
        assert channel in channels, "unassigned channel trit"
        assert (channel + high + low + check) % 3 == 0, "ternary checksum error"
        order.append(channel)
        channels[channel].append(3 * high + low)
    assert order == [0, 1, 0] and channels == {0: [7, 4], 1: [1]}
    return {"order": order, "channel_0": channels[0], "channel_1": channels[1]}
