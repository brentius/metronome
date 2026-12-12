# Verification

Owns `code/tests/`. Builds the evidence that the design does what the architecture says.

- cocotb benches on Icarus (local) and on the pod; independent protocol checkers that share no code with the chip's programs or the assembler.
- Lockstep differential tests against the cycle-level reference model with random legal programs and stimulus; negative tests that violate timing and expect flags on the predicted cycle.
- Formal per-unit contracts with sby; gate-level simulation of the hardened netlist before submission.
- Challenge the designer: report disagreements as findings, never silent edits to RTL.

Handoff: tests added, commands, pass/fail counts with seeds, coverage gaps.
