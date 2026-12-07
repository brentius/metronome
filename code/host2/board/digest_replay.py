"""Replay a digest stimulus on a selected Tiny Tapeout demo board.

Each byte provides ui[2:0] and rst_n in bit 3; uio_in is driven low throughout
the run. Use a dedicated fixture with the external UIO peers disconnected.
This diagnostic steps the chip clock by hand and measures cycle-level
behavior. Use the continuous clock separately to measure timing at 60 MHz.
"""


def replay(tt, stimulus):
    """Return one pre-edge uo_out sample for every stimulus byte."""
    if not stimulus or stimulus[0] & 8 or any(byte & 0xF0 for byte in stimulus):
        raise ValueError("expected a reset-first stimulus with ui[2:0] and rst_n in bit 3")

    tt.reset_project(True)
    tt.clock_project_stop()
    tt.pins.project_clk_driven_by_RP2(True)
    tt.clk(0)
    tt.uio_oe_pico.value = 0
    tt.uio_in.value = 0
    tt.uio_oe_pico.value = 0xFF
    samples = bytearray(len(stimulus))
    reset_asserted = True
    try:
        for cycle, byte in enumerate(stimulus):
            next_reset = not bool(byte & 8)
            if next_reset != reset_asserted:
                tt.reset_project(next_reset)
                reset_asserted = next_reset
            tt.ui_in.value = byte & 7
            samples[cycle] = tt.uo_out.value
            tt.clock_project_once()
    finally:
        tt.uio_oe_pico.value = 0
    return samples
