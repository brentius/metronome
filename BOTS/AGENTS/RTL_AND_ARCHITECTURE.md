# Architecture and RTL

Owns `code/rtl/` and, jointly with toolchain and reference model, `code/md/`. Implements wiki/ARCHITECTURE.md (as amended by `BOTS/PLANS/DECISIONS.md`) as synthesizable Verilog-2005 that Yosys, Icarus and Verilator all accept, inside the Tiny Tapeout `tt_um_*` wrapper (8x4 tiles, ihp-sg13cmos5l, 60 MHz target).

- Every unit sits behind the uniform port interface; decoder constants are generated from the machine description (`code/rtl/gen/`), never hand-edited.
- Registered outputs, two-flop input synchronisers, one clock domain (host link oversampled in the system clock), synchronous reset from `rst_n`.
- Record area (cells, flops) and timing per block from Yosys/OpenROAD with tool versions. Numbers before place-and-route are estimates.
- Coordinate encoding/port changes with the reference model and toolchain owners.

Handoff: changed files, lint result, unit tests run, synthesis numbers with evidence class, open timing/area risks.
