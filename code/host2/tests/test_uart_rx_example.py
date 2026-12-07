"""Model check of code/host2/examples/uart_rx.mas (115200 8N1 receiver on P0).

Evidence class: model simulation on the v2 cycle-level reference model (independent of the Lean `Scenario` proof).
Drives the RX pin with per-bit lengths `round((k+1)*T) - round(k*T)`, `T = (3125/6) * permille/1000`, then reads
HOSTSTAT (0x2406) and HOSTOUT (0x2405) over the model's SPI host link.  Run with `python -m pytest
code/host2/tests/test_uart_rx_example.py -q` from `code/host2`.
"""
from common import *                                    # noqa: F401,F403  (Chip, load, example, IDLE)
from metronome2 import spi

CTRL = m.HOST_MAP["CTRL_BASE"]
HOSTOUT = CTRL + 5
HOSTSTAT = CTRL + 6


def bit_ends(permille, k):
    """Round k sender bits to cycles: nominal T = 3125/6 cycles at 60 MHz (exact rational sum)."""
    return (k * 3125 * permille + 3000) // 6000


def frame_wave(byte, permille=1000, stop=1):
    """One 8N1 frame as a list of uio_in[0] levels with per-bit cycle lengths."""
    levels = [0] + [(byte >> i) & 1 for i in range(8)] + [stop]
    out = []
    for k, lv in enumerate(levels):
        out += [lv] * (bit_ends(permille, k + 1) - bit_ends(permille, k))
    return out


def read_reg(chip, addr):
    """One SPI register read with the RX line held high; returns the byte."""
    fr = spi.read_frames(addr, 1)
    outs = [chip.step(f, 1) for f in fr]
    return spi.decode_read(fr, outs, 1)[0]


def receive(byte, permille=1000, gap=137, stop=1, settle=300):
    chip = Chip()
    load(chip, example("uart_rx"))
    for _ in range(20):
        chip.step(IDLE, 1)
    for level in [1] * gap + frame_wave(byte, permille, stop):
        chip.step(IDLE, level)
    for _ in range(settle):
        chip.step(IDLE, 1)
    stat = read_reg(chip, HOSTSTAT)
    out = read_reg(chip, HOSTOUT)
    assert [t.LATE for t in chip.threads] == [0] * 6, [t.LATE for t in chip.threads]
    assert [t.OVR for t in chip.threads] == [0] * 6, [t.OVR for t in chip.threads]
    assert chip.ctrl.CONFLICT == 0
    assert all(ln.TAPMISS == 0 for ln in chip.lines)
    return stat, out


def test_uart_rx_nominal_bytes():
    for b in (0x00, 0x01, 0x55, 0x80, 0xA5, 0xAA, 0xFE, 0xFF):
        stat, out = receive(b)
        assert stat == 0x02, (hex(b), stat)
        assert out == b, (hex(b), hex(out))


def test_uart_rx_baud_error_sweep():
    for permille in (950, 975, 1000, 1025, 1050):
        for b in (0x00, 0x55, 0xAA, 0xFF):
            stat, out = receive(b, permille)
            assert stat == 0x02 and out == b, (permille, hex(b), stat, hex(out))


def test_uart_rx_rejects_bad_stop():
    stat, out = receive(0x5A, 1000, stop=0)
    assert stat & 0x02 == 0 and out == 0, (stat, out)


if __name__ == "__main__":
    for permille in (1000, 950, 1050):
        for b in (0x00, 0x55, 0xAA, 0xFF):
            print(permille, hex(b), receive(b, permille))
    print("bad stop", receive(0x5A, 1000, stop=0))
