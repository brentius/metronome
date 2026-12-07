"""JTAG data-register scan against the independent IEEE 1149.1 TAP model."""
import indep_more as ind
import pytest
from libharness import *
from score import Codec, check, parse

SRC = lib_text("jtag")
PATH = ["TLR", "RTI", "SelDR", "CapDR", "ShDR"]


def scan_events(tdi, tdo):
    return [("treset",), ("tdi", tdi), ("tdo", tdo)]


def test_parses_and_checks():
    assert [str(d) for d in check(parse(SRC)) if d.code.startswith("E-")] == []


def test_every_byte_value_through_the_tap_model():
    c = Codec(parse(SRC))
    ev, want = [], []
    for v in range(256):
        tdi, tdo = v, v ^ 0xA5
        ev += scan_events(tdi, tdo)
        want.append((tdi, tdo))
    enc = c.encode_all(ev)
    b = enc.bus
    scans = ind.jtag_decode(b["tck"], b["tms"], b["tdi"], b["tdo"])
    assert len(scans) == 256
    for s, (tdi, tdo) in zip(scans, want):
        assert len(s["tdi"]) == 9 and s["tdi"][8] == 0                       # 8 field bits + the exit clock's pad bit
        assert sum(bit << i for i, bit in enumerate(s["tdi"][:8])) == tdi
        assert sum(bit << i for i, bit in enumerate(s["tdo"][:8])) == tdo
        # Capture-DR, Shift-DR entered then eight shifts with TMS=0 (the ninth shift is the TMS=1 clock), Exit1-DR, Update-DR, Run-Test/Idle
        assert s["path"] == ["CapDR"] + ["ShDR"] * 9 + ["Ex1DR", "UpdDR", "RTI"]
    assert {v for v, _ in want} == set(range(256)) and {w for _, w in want} == set(range(256))


def test_tap_is_reset_by_five_tms_ones_from_any_state():
    """The independent TAP model: five TMS=1 clocks reach Test-Logic-Reset from each of the sixteen states."""
    for s0 in ind.TAP:
        s = s0
        for _ in range(5):
            s = ind.TAP[s][1]
        assert s == "TLR"


def test_codec_decodes_its_scan():
    c = Codec(parse(SRC))
    enc = c.encode_all(scan_events(0x5A, 0xC3))
    r = c.decode("device", enc.bus)
    assert r.ok, r.notes
    assert [e for e in r.events if e[0] in ("tdi", "tdo")] == [("tdi", 0x5A), ("tdo", 0xC3)]


def test_compiled_probe_captures_exactly_eight_bits_for_every_byte():
    from test_compiled_gaps import run_model

    for tdi in range(256):
        run_model("jtag", (tdi, tdi ^ 0xA5))


@pytest.mark.parametrize("width", [1, 3])
def test_compiled_probe_pads_a_short_fixed_duplex_capture(width):
    from harness import scorec
    from metronome2.regs import errsum

    text = SRC.replace("tdi:u8", f"tdi:u{width}").replace("tdo:u8", f"tdo:u{width}")
    c = scorec.compile_score(text, "probe", "tck=O8 tms=O9 tdi=O10 tdo=P0")
    chip = new_chip(c)
    chip.backdoor_write(HM["DATA_BASE"], b"\x05")
    stream_reg(chip, 0, "LEN", 1, 2)
    stream_rewind(chip, 0)
    hostin(chip, 1)
    trace = [[], [], [], []]
    rises = clock = 0
    for _ in range(24 * 60):
        i = rises - clock - 9
        tdo = (0x03 >> i) & 1 if 0 <= i < width else 0
        uo, _, _ = chip.step(IDLE, tdo)
        clk = pin_level(8, uo, 0)
        rises += int(clk and not clock)
        clock = clk
        for signal, value in zip(trace, [clk, pin_level(9, uo, 0), pin_level(10, uo, 0), tdo]):
            signal.append(value)
    scan, = ind.jtag_decode(*trace)
    assert scan["tdi"] == [(0x05 >> i) & 1 for i in range(width)] + [0]
    assert scan["tdo"] == [(0x03 >> i) & 1 for i in range(width)] + [0]
    r = chip.mem.streams[1]
    assert (r.POS, r.BIDX, chip.mem.data[0x400]) == (1, 0, 0x03 & ((1 << width) - 1))
    assert errsum(chip) == 0


def test_device_still_requires_a_follower_template():
    import scorec
    with pytest.raises(scorec.CompileError) as e:
        scorec.compile_score(SRC, "device", "tck=P1 tms=P2 tdi=P3 tdo=O8", follow_period=240)
    assert e.value.code == "E-UNSUPPORTED" and "follower template" in str(e.value)
