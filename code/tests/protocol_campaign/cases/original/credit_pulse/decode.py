"""Read request bits and credit responses from the resolved wire pair."""

from itertools import groupby

NEGATIVE_CONTROL = (8, 1)


def decode(words):
    runs = [(state, len(list(cells))) for state, cells in groupby(words)]
    assert runs[0] == (3, 2) and len(runs) == 13, "bad exchange envelope"
    requests, credits = [], []
    for start, idle in ((1, 3), (7, 2)):
        first, separator, second, turnaround, grant, recovery = runs[start:start + 6]
        assert separator == (3, 1) and turnaround == (3, 2) and recovery == (3, idle), "bad release interval"
        assert first[0] == second[0] == 2, "request must pull only its own lane low"
        assert first[1] in (1, 2) and second[1] in (1, 2), "invalid request pulse width"
        assert grant[0] == 1 and grant[1] in (1, 2), "invalid credit pulse"
        requests.append(2 * (first[1] - 1) + second[1] - 1)
        credits.append(grant[1] == 2)
    assert requests == [2, 2] and credits == [False, True], "wrong request or retry outcome"
    return {"requests": requests, "credit_granted": credits}
