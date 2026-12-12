# Overnight competition demos

Baseline 1b9257d plus the in-progress Lean E2E working tree. Preserve pending changes and keep the v4 RTL and host map frozen. Official FAQ re-read 2026-11-30. User authorizes autonomous implementation of non-UART on-chip learning, concurrent/bridged protocols, and the Lean-to-board digest.

1. Build a bounded Manchester learner and fresh-response firmware using the existing capture, stream, timing line and move machinery. Supply an image and check output with an independent decoder. Existing CRC learning covers decoded training data and remains a separate demonstration.
2. Build a UART-to-SPI firmware bridge with on-chip buffering and simultaneously active receive and transmit paths. Show exact bytes and overlap with a pin-level test, document the wiring and the buffer bounds.
3. Extend the E2E Lean framework with one reproducible SPI-loaded digest fixture and the generic bounded refinement fact that can justify its expected digest. Check actual RTL readout in simulation and document a deterministic board recipe with the limits of the digest.
4. Run focused tests, independent checks where available, and a broader relevant regression. Record simulation and proof evidence and any prerequisites for silicon measurements.

Root owns status and Manchester. DeepSeek subsets own their new files, keep the shared index and root imports untouched, and leave pre-existing work intact. The already dirty Lean workspace contains the required E2E baseline so the digest delegate uses shared checkout with separate files.

## Final checkpoint

All three demonstrations passed their defined model, RTL and applicable
Lean checks. The independent Manchester review led to the tap fix and
stronger board instructions. The digest implementation uses a linear
machine pass in place of the prototype that repeatedly recomputed whole
prefixes. The precise SPI/reset stimuli were checked byte for byte against
Lean. The implementations and evidence are local with the pre-existing
index preserved. [Results and recipes](../../data/processed/overnight_demos_20261130/report.md)
