# Protocol campaign expansion

**Goal.** Reach 50 protocol families in the programmable v4 pin campaign by adding 24 published and 15 original examples. The existing 15 vectors cover 11 families. Different modes and speeds of the same protocol count once.

**Design.** Reuse the host SPI loader, line timer, output LUTs, and pin-only RTL/behavioral-SRAM lockstep bench. Bounded vectors let us exercise distinct digital timing, coding, and framing with the same hardware. Interactive firmware would test live decisions but requires additional implementation per protocol, so the new catalog measures framed waveform replay and retains links to existing live examples. Each new directory keeps its contract, encoder, and independently written decoder together. The checker receives the observed wire cells and must reject a targeted corrupt cell. The bench also checks exact cycle timing, output enable, reference agreement, and runtime flags.

**Constraints.** Revision `1b9257d`, four campaign GPIOs, nominal 60 MHz, at most 240 program words per new trace. Preserve existing cases, unrelated in-progress work, and raw evidence. The campaign makes bounded digital replay claims. Endpoint, analog, synthesis, and hardware evidence require separate checks.

## Ownership and checks

- [x] Inventory and read the competition FAQ, current call sites, and prior evidence.
- [x] DeepSeek delivered 12 clocked, 12 timing, and 12 original cases, each with its own contract and independent decoder.
- [x] Orchestrator integrated registration, decoding, source hashes, and the three reserved originals. Verified 57 campaign tests and audited 54 RTL vectors against the final source.
- [x] Preserve the raw captures, recheck their timing and SPI status, and document the scope in `data/processed/protocol_expansion_20261201/report.md`.
- [x] Fix the I²S left-channel WS edge found by independent review, add the boundary regression, rerun RTL, and regenerate the final capture audit.
