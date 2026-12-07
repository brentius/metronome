import Metronome.E2E.UartTxSpec
import Metronome.E2E.Chip

-- `lake env lean e2e/PrintAxiomsSpec.lean`: axioms of the transparent UART theorem and the generic layers.
#print axioms Metronome.E2E.UartTx.uart_tx_chip
#print axioms Metronome.E2E.UartTx.uart_tx_chip_all
#print axioms Metronome.E2E.protocol_chip
#print axioms Metronome.E2E.protocol_sound_factored
#print axioms Metronome.E2E.chip_pins_upto
