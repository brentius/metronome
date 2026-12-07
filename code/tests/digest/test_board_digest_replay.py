"""Check the order of pin setup, sampling and manual clock pulses."""

import sys
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "host2"))


class FakeDemoBoard:
    def __init__(self):
        self.ui_in = SimpleNamespace(value=0)
        self.uo_out = SimpleNamespace(value=0x80)
        self.uio_in = SimpleNamespace(value=0xFF)
        self.uio_oe_pico = SimpleNamespace(value=0)
        self.pins = SimpleNamespace(project_clk_driven_by_RP2=lambda drive: None)
        self.pulses = []
        self.resets = []
        self.clock_stopped = False

    def reset_project(self, asserted):
        self.resets.append(asserted)

    def clock_project_stop(self):
        self.clock_stopped = True

    def clk(self, level):
        assert level == 0

    def clock_project_once(self):
        assert self.clock_stopped
        assert (self.uio_in.value, self.uio_oe_pico.value) == (0, 0xFF)
        self.pulses.append((self.ui_in.value, self.resets[-1]))
        self.uo_out.value += 1


def test_replay_samples_before_each_pulse():
    from board.digest_replay import replay

    tt = FakeDemoBoard()
    assert replay(tt, bytes((0x02, 0x02, 0x0A, 0x0D))) == b"\x80\x81\x82\x83"
    assert tt.pulses == [(2, True), (2, True), (2, False), (5, False)]
    assert tt.resets == [True, False]
    assert tt.uio_oe_pico.value == 0
