# Reference model

Owns `sim/reference/`. Cycle-level model of the whole chip behind the `tt_um` pins (front end, beat generators, engines, scheduler, units, staged commits, host link) used as the oracle for RTL lockstep tests; a beat-level view used to state program meaning. Pure Python, deterministic, depends only on the machine description and the program image format.

- The model is the oracle for RTL differential tests: pin outputs, output enables and every sticky flag, cycle by cycle.
- Keep it readable; it is part of the write-up. Document each behaviour the architecture left open and record it in DECISIONS.md.

Handoff: model changes, tests run (`pytest sim/reference`), behaviours chosen, mismatches found against RTL.
