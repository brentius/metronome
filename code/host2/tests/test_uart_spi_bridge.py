"""Pin-level model test of code/host2/examples/uart_spi_bridge.mas.

Evidence class: cycle-level metronome2 model (independent of the Lean proof and of the RTL).
UART peer bytes are driven on `uio_in[0]` as 120000 baud 8N1; SPI traffic is decoded only from
the output pins `uo_out[2]` (SCK), `uo_out[3]` (MOSI) and `uo_out[4]` (CS_N), MSB first on
SCK rising edges while CS_N is low.  Received bytes are buffered in DATA SRAM by stream S0
(0x1000..0x1003) and read back over the host link in the bound/overflow tests.  The program
image is applied with the ordered host writes (backdoor) except in
`test_program_loads_over_spi_and_forwards`, which sends the whole image over the
cycle-accurate SPI host link first.

Run from `code/host2`:  python -m pytest tests/test_uart_spi_bridge.py -q
"""
from common import IDLE, example, load, spi_load
from metronome2 import Chip, m, spi

CTRL = m.HOST_MAP["CTRL_BASE"]
DATA = m.HOST_MAP["DATA_BASE"]
HOSTOUT = CTRL + 5
HOSTSTAT = CTRL + 6
L1_CTL = m.HOST_MAP["LRT_BASE"] + 8 * 1 + 2

BIT = 500            # 60 MHz / 120000 baud
FRAME = 10 * BIT     # 5000 cycles
N_SLOTS = 4

# Flag assignment used by the program.
READY = 0b0001_1110        # F4..F1: published bytes 0..3 (set-only, written by core 0)
FRAME_ERR = 0b0010_0000    # F5
OVERRUN = 0b0100_0000      # F6
INITED = 0b1000_0000       # F7


def frame_wave(byte, stop=1):
    """One 8N1 frame as a list of uio_in[0] levels, one entry per cycle."""
    levels = [0] + [(byte >> i) & 1 for i in range(8)] + [stop]
    return [lv for lv in levels for _ in range(BIT)]


def idle(n):
    return [1] * n


def decode_spi(out_pins):
    """Independent SPI mode-0 decoder over (uo, uio_out, uio_oe) pin samples.

    Returns one (byte, CS falling cycle, CS rising cycle) per transaction.
    SCK = uo[2], MOSI = uo[3], CS_N = uo[4].
    """
    bits, out = [], []
    prev_sck, prev_cs = 0, 1
    cs_start = 0
    for i, (uo, _, _) in enumerate(out_pins):
        sck, mosi, cs = (uo >> 2) & 1, (uo >> 3) & 1, (uo >> 4) & 1
        if cs and not prev_cs:
            assert len(bits) == 8, f"expected eight clocks before CS_N rose at cycle {i}: {bits}"
            out.append((int("".join(map(str, bits)), 2), cs_start, i))
        if not cs and prev_cs:
            bits, cs_start = [], i
        if cs:
            assert not sck, f"SCK high while CS_N high at cycle {i}"
        elif sck and not prev_sck:
            bits.append(mosi)
        prev_sck, prev_cs = sck, cs
    assert prev_cs, "SPI transaction still active at end of trace"
    return out


def run(chip, levels):
    """Step the model with a fixed host-link idle and the given uio_in[0] waveform."""
    return [chip.step(IDLE, lv) for lv in levels]


def host_read(chip, addr, n=1):
    """Read `n` bytes over the real SPI host link, holding UART RX high."""
    fr = spi.read_frames(addr, n)
    outs = [chip.step(f, 1) for f in fr]
    return spi.decode_read(fr, outs, n)


def host_write(chip, addr, data):
    for f in spi.write_frames(addr, bytes(data)):
        chip.step(f, 1)


def check_clean(chip):
    """No sticky error other than the deliberately checked FLAGS bits."""
    assert not (chip.ctrl.CONFLICT or chip.ctrl.MEMHAZ or chip.ctrl.CWOVR or chip.contract_violations)
    assert all(t.LATE == 0 for t in chip.threads)
    assert all(t.OVR == 0 for t in chip.threads)
    assert all(ln.TAPMISS == 0 for ln in chip.lines)
    assert all(s.STARVED == 0 for s in chip.mem.streams)


def loaded_chip(over_spi=False):
    chip = Chip()
    prog = example("uart_spi_bridge")
    if over_spi:
        cycles, cfg_cycles = spi_load(chip, prog)
        assert cycles > 0
        assert not chip.contract_violations, chip.contract_violations
        gaps = [b - a for a, b in zip(cfg_cycles, cfg_cycles[1:])]
        if gaps:
            assert min(gaps) >= 128, min(gaps)       # D24: one host write per completed SPI byte
    else:
        load(chip, prog)
    # Let both lines start and the host link settle with the UART line idle high.
    run(chip, idle(200))
    assert chip.lines[0].RUN == 0 and chip.lines[0].ARM == 1   # UART line waits for a start edge
    assert chip.lines[1].RUN == 1                              # SPI clock free-running
    return chip


def test_program_loads_over_spi_and_forwards():
    chip = loaded_chip(over_spi=True)
    data = [0xA5, 0x3C]
    levels = idle(1000)
    for b in data:
        levels += frame_wave(b)
    levels += idle(9000)
    decoded = decode_spi(run(chip, levels))
    assert [d[0] for d in decoded] == data, [hex(d[0]) for d in decoded]
    assert list(host_read(chip, DATA, len(data))) == data
    assert chip.flags.F == INITED | 0b0001_1000        # bytes 0 and 1 published (F4, F3); set-only
    check_clean(chip)


def test_exact_bytes_and_overlap():
    data = [0x00, 0xFF, 0xA5, 0x5A]
    chip = loaded_chip()
    levels = idle(1000)
    for b in data:
        levels += frame_wave(b)
    levels += idle(8000)
    decoded = decode_spi(run(chip, levels))
    assert [d[0] for d in decoded] == data, [hex(d[0]) for d in decoded]
    assert list(host_read(chip, DATA, N_SLOTS)) == data
    assert chip.flags.F == INITED | READY              # all four published, set-only
    check_clean(chip)

    # Every byte n leaves while frame n+1 is being received: the CS_N-low window intersects
    # the next frame's 5000-cycle input window by a wide margin.
    for n, (_, cs_a, cs_b) in enumerate(decoded[:-1]):
        nxt_start = 1000 + (n + 1) * FRAME
        nxt_end = nxt_start + FRAME
        overlap = min(cs_b, nxt_end) - max(cs_a, nxt_start)
        assert overlap > 1000, (n, hex(data[n]), cs_a, cs_b, nxt_start, nxt_end, overlap)
        assert cs_a < nxt_end


def test_sram_queue_buffers_four_then_overflow_drops_fifth():
    chip = loaded_chip()
    host_write(chip, L1_CTL, [0])                 # stop the SPI clock: no consumer
    sent = [0x11, 0x22, 0x33, 0x44, 0x55]
    levels = idle(500)
    for b in sent:
        levels += frame_wave(b)
    levels += idle(1000)
    trace = run(chip, levels)
    assert decode_spi(trace) == []                # line 1 stopped: nothing leaves
    stat = host_read(chip, HOSTSTAT)[0]
    out = host_read(chip, HOSTOUT)[0]
    assert stat == 0x02, hex(stat)                # OUTV set
    assert out == 0xE3, hex(out)                  # overflow report
    assert chip.flags.F == INITED | READY | OVERRUN
    assert list(host_read(chip, DATA, N_SLOTS)) == sent[:N_SLOTS]   # four frames in SRAM
    check_clean(chip)

    host_write(chip, L1_CTL, [1])                 # restart the consumer
    decoded = decode_spi(run(chip, idle(22000)))
    assert [d[0] for d in decoded] == sent[:N_SLOTS], [hex(d[0]) for d in decoded]
    assert chip.threads[1].EN == 0                # one-shot: SPI thread stopped after four bytes
    check_clean(chip)


def test_framing_error_is_rejected_then_good_byte_forwarded():
    chip = loaded_chip()
    levels = idle(500) + frame_wave(0x5A, stop=0) + idle(1500)
    trace = run(chip, levels)
    assert decode_spi(trace) == []
    assert host_read(chip, HOSTSTAT)[0] == 0x02
    assert host_read(chip, HOSTOUT)[0] == 0xE2
    assert chip.flags.F == INITED | FRAME_ERR
    assert list(host_read(chip, DATA, N_SLOTS)) == [0, 0, 0, 0]
    check_clean(chip)

    levels = idle(1000) + frame_wave(0x77) + idle(8000)
    decoded = decode_spi(run(chip, levels))
    assert [d[0] for d in decoded] == [0x77], [hex(d[0]) for d in decoded]
    assert list(host_read(chip, DATA, N_SLOTS)) == [0x77, 0, 0, 0]
    check_clean(chip)


if __name__ == "__main__":
    test_program_loads_over_spi_and_forwards()
    test_exact_bytes_and_overlap()
    test_sram_queue_buffers_four_then_overflow_drops_fifth()
    test_framing_error_is_rejected_then_good_byte_forwarded()
    print("uart_spi_bridge: all model checks passed")
