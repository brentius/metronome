# v3 candidate list: ideas from rival entries (2026-11-14)

Status: **being implemented on branch `metronome-v3.0` (user go, 2026-11-16); see [V3_PLAN.md](V3_PLAN.md) and D38-D44.** r4b on `metronome-v2.0` stays the fallback. Original status: proposal. Nothing here changes r4b. The rule that governs every RTL item: keep r4b as the fallback and reopen RTL only once the r4b submission path is proven. RTL changes are bundled into one reopen.

Sources: the rival READMEs saved in `data/raw/competitor_scan_20261113/readmes/` and PRISM's `docs/info.md` saved beside them. Rival claims are **self-reported and unverified**. All Metronome area figures here are **estimates**, not synthesized. The current margin is synthesized logic of 274.9k µm² against a routing limit of about 300k µm² (r4b).

## Handoff (2026-11-14): software items implemented (rival-ideas thread; merge into STATUS.md)

**Objective.** The user asked to evaluate this list, take the best ideas, implement them and run the tests autonomously.

**Base and state.** Base revision e8f669f, working tree only. Nothing committed or pushed, and no cloud jobs were started. The parallel "Creative Ideas" thread owns `code/score/*`, the spec, `constrain`/`certify.py` and §2 item 4; none of those were touched here.

**Selection.**
- **Done:** §2 items 1, 2, 5, 7 and 8.
- **Deferred:**
  - §2 item 3 (listener): needs a new two-wire input-only template, a larger compiler change.
  - §2 item 6 (autobaud): needs a decision on whether the run-time divider is writable.
  - §2 item 9 (write-up items).
  - §3 RTL bundle: the rule above stands, r4b first. No local Verilog simulator is available, and lockstep needs authorized compute.
  - §5 (FPGA).

**Verified delta (simulation, v2 cycle model plus the independent reference codec):**
- **Stress** (`code/scorec/scorec/stress.py`, `test_stress.py`, 9 tests). Faults are applied as score-to-score transforms: tempo, CRC init flip, constant-byte flip and terminal arguments. Each one is checked by two codecs (the original rejects, the stressed one accepts). The receiver compiled from the nominal score flags the fault: the Ethernet CRC fault gives status 4, a UART framing error gives 2.
- **Transcription** (`code/host2/transcribe/`, `code/tests/transcribe`, built by a Sonnet subagent):
  - Infers UART framing, rate (worst error 0.05% at ±1.5% clock error and ±2 samples of jitter), parity and stop bits.
  - Classifies Manchester, and searches the catalogue for CRCs.
  - Emits a checked score; the replay on the model matches the bytes decoded with the hidden score's codec.
  - Bit order is assumed, not inferred.
- **Compiler fixes found by transcription** (`tx.py`, `api.py`, `test_coding.py`, 12 tests):
  - A parity field was read from the host mailbox. It is now computed on LF0 as a width-1 CRC.
  - `invert` was ignored. It is now applied to every coded bit.
  - MSB-first fields narrower than 8 bits went out shifted by one bit; they are now pre-shifted.
  - Receivers, full-duplex senders and the bus template refuse parity and `invert`.
- **Duet** (`test_duet.py`, 11 tests): two compiled chips back to back for UART, SPI, I2C (including an address NACK) and Ethernet.
- **Mutation** (`test_mutation.py`, 14 tests): all score mutants are killed. In the image bit-flip sample, 18 of 80 were killed and 62 were equivalent at the pins; no mutant changed the pins and survived (`data/processed/v3_rival/image_mutants_uart.json`).
- **Sweep** (`code/host2/sweep/uart_shmoo.py`, `test_sweep.py`; output in `data/processed/v3_rival/uart_shmoo.{json,png}`):
  - The pass region is contiguous at every sample point, and each measured edge lies 0.5 to 0.8 points inside the calculated ideal window. At 50% the measured window is −4.75%..+4.56% against a calculated ±5.26%.
  - The gap is consistent with start latency and re-arm time, but that cause is not separately measured.

**Regression on the combined tree (both threads):** scorec plus transcribe **188 pass** (9 min), score **174**, host2 **67**, v2 model **43**.

**Open.**
- Receive-side parity and `invert` are not implemented.
- Two mailbox fields of different widths share the SH0 configuration (pre-existing; not exercised).
- Duet and stress have no RTL lockstep yet.

**Next.** Listener projection, then an RTL lockstep of the duet images when compute is authorized.

## 1. What we already match

Don't spend effort on these. They're parity, so the write-up only needs to say so clearly.

| Rival practice | Who | Metronome evidence |
|---|---|---|
| Lockstep of RTL against a model, every cycle | Tejas, escapement, Pinwheel | `wiki/VERIFICATION.md` §2, at RTL and post-route gate level |
| Random programs or a differential fuzzer | Abagel, Arka, Tejas | `random_N` lockstep scenarios |
| Formal unit proofs with planted mutants | Loom, fipe, Tejas | `wiki/VERIFICATION.md` §3: 9 of 9 mutants rejected |
| Baud error and corrupt-frame tests | Loom, Tejas | `uart_rx` at ±2% and with a bad stop bit |

## 2. Software and compiler work, no RTL (do these)

Ordered by value per effort. Each one also strengthens the "one score, many projections" story.

1. **Stress projection: fault injection from the score** (fipe `crc arm_corrupt`, SPEX Stress, Tejas jitter injection).
   - **Mechanism:**
     - `stress` modifiers in a score: corrupt CRC bit k, drop or extra stuff bit, glitch a bit, shorten the stop bit.
     - Tempo offsets: ±x% rate, edge placed at the earliest or latest point of the legal window.
   - **Why it fits Metronome:**
     - The rational divider and hold/stretch place errors exactly, on the beat. Tempo is our home ground.
     - CRC corruption is an accumulator XOR before the CRC bits leave through a move. To check: confirm the CRC output passes through a move path in SPEC v2 §6.1.
   - **Acceptance:** each stress mode is checked by the independent codec, which rejects the frame, plus a lockstep scenario.

2. **Transcription: record a wire, emit a score** (escapement "record it, speak it", humphrey's Protocol Inference Tile with CRC recovery). This is the "play by ear" idea, done in software.
   - **On chip:** a thread samples the pins every beat into a receive stream. This is the beat-rate logic analyser, needing no hardware.
   - **On the host, the tool:**
     - Infers bit time, idle level, framing, Manchester/NRZI coding and stuffing.
     - Brute-forces common CRC polynomials over the captured frames.
     - Emits a `.score` file.
   - **Demo:** capture an unknown transmitter, transcribe it, and replay it with Metronome as the sender. The playback must be identical to the original, checked by the codec.
   - **Note:** humphrey does inference in silicon; we do it on the host with the same outcome, at zero area. Say so explicitly.

3. **Listener projection and arbitration loss** (RelWire: a controller that loses arbitration becomes an observer; SPEX Check; pemu Observer).
   - The compiler projects a third, input-only role from the same score. It flags each violation with a beat timestamp and the grammar position.
   - On a lost `arbitrate`, the role falls into the listener.
   - This completes "one score gives controller, target, listener", and lands on top of the compiler-generality work.

4. **Timing certificate** (RelWire `--certify` table in ns with margins; escapement certificates). **Done 2026-11-14, D36:** `constrain` plus certificate, SPEC_V2_SCORE.md 18.1. It is measured, not closed-form.
   - The compiler prints each `constrain` clause three ways: the spec bound, the guaranteed value at a given clock and divider, and the margin.
   - This is cheap for us. The fixed t+3 pipeline and rational divider make the guaranteed edge times closed-form.
   - It pairs with the language `constrain` proposal.

5. **Characterisation sweep** (fipe bench sweeps and hole detection; Tejas phase-offset device models).
   - A host script sweeps tempo and phase against a device model, or a real device. It bisects each to the pass/fail edge and plots a margin "shmoo".
   - It reuses the stress projection. This is a visible tempo demo and a figure for the write-up.

6. **Autobaud / LIN sync** (Loom LIN slave tolerating a master 14% off).
   - **Plan A:** a follower line with windowed re-alignment measures the sync field.
   - **Plan B, if a core can't rewrite a line's divider at run time:** the host reads a counter and sets the divider before the frame.
   - To check: whether a divider is a move destination in SPEC v2.

7. **Program mutation testing** (Tejas). We mutate the RTL, but not the programs or scores.
   - Mutate the compiled programs and the scores: wrong bit order, off-by-one length, wrong polynomial. Require that the independent codecs catch each mutant.
   - This proves the checkers have teeth.

8. **Duet in simulation: two Metronomes talking** (humphrey's two-chip round trip, 16/16).
   - Run two RTL instances, controller and target compiled from one score, wired back to back.
   - This is the executable form of the duet proof.

9. **Write-up items.**
   - A requirement-to-evidence map like fipe's `docs/challenge.md`: every judging criterion mapped to a file.
   - A netlist CDC check script like fipe's `cdc_check.py`: every asynchronous input passes a 2-flop synchroniser, run on the post-route netlist.
   - A gate-level power figure for idle and UART, as escapement reports.

## 3. RTL bundle, if we reopen once

| Item | Source of idea | Area (estimated) | Why it's worth it |
|---|---|---|---|
| Per-pin live-input mode on pin tables (swap one symbol-bit input for a selected live pin) | our v1 `ARCHITECTURE.md` 6.3; reacts like PRISM and Loom | 3k to 5k µm² | Read-back on wired-AND buses, I2C acknowledge, CAN and I2C arbitration, pass-through. Reaction in about 3 cycles instead of the next beat. |
| Freeze, single-beat step, and host readback of program counter and flags | Arka's breakpoints and single-step; PRISM's debugger | about 2k to 4k µm² | A real debugger story at low cost. Trace stays in software (§2 item 2). |
| **Execution digest:** 32-bit MISR over output and output-enable pins each cycle, readable by the host | escapement's "checks silicon against the model with one read" | about 1.5k to 2.5k µm² | The model computes the same digest. On silicon or an FPGA, one SPI read proves cycle-exact agreement over millions of cycles. This is the strongest bring-up evidence per µm². |

Bundle total is about 7k to 12k µm² (estimated), against roughly 25k µm² of margin. It would need a full physical re-closure: setup at the slow corner (r4b +2.284 ns) and hold at the fast corner (+0.100 ns, the tight one). Breakpoint-on-condition (Arka) is the next item if area is left over. It's a compare against a program counter, about 1k µm², and should not be added if hold closure is marginal.

### 3a. If a chip change is approved (2026-11-14)

The rule: spend at most about 15k µm² of the roughly 25k µm² margin. The rest stays free for routability; r4b took several attempts to qualify, and a full die multiplies attempts. All figures are estimates.

Bundle, in priority order:

1. **Live-pin input on the pin tables**, 3k to 5k µm². It's the only item that changes which protocols we can do.
2. **Execution fingerprint (MISR)**, 1.5k to 2.5k µm².
3. **Debug:** freeze, single-beat step, and readback of program counter and flags. 2k to 4k µm².
4. **Edge capture into a stream**, 3k to 5k µm².
   - **What it does:** on a change of any selected pin, push {pins, cycles since the last edge} into a receive stream.
   - **Resolution:** one 16.7 ns clock cycle at 60 MHz, instead of one beat.
   - **What it enables:**
     - Transcription (§2 item 2) of fast or unknown wires, without guessing a beat first.
     - A real logic analyser.
     - The sweep (§2 item 5) measures device edges rather than just pass or fail.
   - **Limits:** it reuses the stream, so no new memory. Edge bursts are bounded by the shared RAM port, so it suits captures, not continuous streaming at full rate.
   - **To check:** the stream write width, and how arbitration on the RAM port handles back-to-back edges.

Bundle total: about 10k to 16k µm².

Still not added:
- **A full extra input on every pin table** (+15k to 25k µm²). The per-pin mode bit gets most of the benefit.
- **The items in §4.**

**Making more room.** The only real lever is trimming existing resources: a thread (6 to 5) or a line (4 to 3), and only if the example scores never use them. Needs first:
- a per-block area breakdown from the r4b synthesis;
- a usage census over the example scores.

Not measured yet.

**Process and schedule:**
1. **Model first.** Update SPEC v2 and the cycle model first. Then the RTL, with lockstep scenarios for each new unit, a formal contract for each, and mutants.
2. **Separate branch.** Run the physical flow on a separate branch, keeping r4b untouched as the fallback.
3. **Freeze date.** Freeze the RTL around 2026-12-15. That leaves about a month of closure before the 2027-01-18 deadline.
4. **Fallback.** If the run hasn't qualified on every gate by about 2027-01-05, submit r4b.
5. **Software in parallel.** The software items in §2 proceed independently either way.

## 4. Rejected

| Idea | Who | Why not |
|---|---|---|
| On-chip CPU host (RISC-V) | PRISM | Area, and the RP2350 already is the host. It sits in PRISM's lane. |
| IHP SRAM program or data macro | Pinwheel, Abagel | About 45k to 60k µm² and a new floorplan. Already rejected in U9. |
| Independent hardware observer with its own trace SRAM | pemu | RAM area. The software trace through a stream (§2 item 2) covers it at beat resolution. |
| Hardware protocol inference | humphrey | Done on the host instead (§2 item 2). |
| Clock gating of idle threads for power | escapement | It reopens clock-tree and hold closure for a criterion that isn't judged. Report power instead. |
| Edge timestamps finer than the beat | Arka, pemu | Needs a counter plus RAM-port bandwidth. Beat resolution is enough for transcription because the line can run a fast beat. |
| External PSRAM | PRISM | It costs the open-drain pins that shared buses need. |

## 5. Hardware evidence (the gap that matters most)

wirelingo, humphrey, Loom, Tick, Pinwheel and others run on an FPGA against real parts or Linux.

- **Plan:** port `src/` to an FPGA board on the RP2350 host path. Run UART, SPI, I2C and Ethernet against real devices.
- **Check:** read back the execution digest, if built, or compare a pin capture against the model.
- **Label every result:** "FPGA, not silicon".
- **Priority:** this is the highest-value item outside the compiler.

## Suggested order

1. Compiler generality, with the listener projection and the certificate (§2 items 3 and 4).
2. Stress, and the sweep demo (§2 items 1 and 5).
3. Transcription (§2 item 2).
4. FPGA bring-up (§5).
5. RTL bundle (§3), only after r4b's submission path is proven.
6. Write-up items (§2 item 9), running alongside throughout.

## 6. Rival snapshot (2026-11-15)

Self-reported claims plus RTL read where noted. Sources: `data/raw/competitor_scan_20261115/`.

- **CPU 1.1** (JLNuijens, `c66bec5`, RTL read). Six fixed protocol FSMs behind a 2-bit mux. The "32 bases" are counters plus a constant table; they reach only a debug nibble and are kept (`(* keep *)`) so synthesis can't remove them. The SRAM "list" sequences (block, rate, byte) through fixed engines. Not a flexibility threat.
- **PRISM** (Ken Pettit, kdp1965; docs read, RTL not read). The closest rival; see `wiki/ARCHITECTURE.md` section 11. It leads on breadth (30 chromas) and authoring familiarity (Verilog via Yosys). Our openings: a timing model and stated-time outputs, verification method (no reference model or formal stated), and timing closure (none stated). He mentioned possibly writing a HardCaml bridge.
- **Pinwheel** (attilio-castano, `28a8803`, README and status read). Lean proofs from protocol to circuit, about 811 Lean files, no `sorry` found by grep. Narrow I/O and protocols. It beats us on formal depth; we beat it on flexibility and breadth. Lesson: label each piece of evidence by kind, as it does.
- **Loom graph engine / Gremlin-Board** (wsb1994, `16e9128`, 2026-09-30, README and config read; a different project from thomasgilbert481's Loom). A PIO-style ISA (pin, wait, delay, shift, fifo, jump, mov, plus CRC), 2 state machines, four 32-word program slots, 6x4 tiles at 50 MHz, written in Amaranth. It reports closed GDS with clean DRC and LVS, +7.66 ns slow-corner setup slack and 14.3% utilisation. Verification: exhaustive bytes 0 to 255 through 10 TX/RX pairs on its interpreter against independent spec languages, Yosys k-induction on the ISA, every ISA encoding run against the Verilog, and a gate-level UART round-trip. Its protocols are honestly scoped byte-level line codecs (no USB packets or CRC, no Ethernet MAC CRC, no CAN arbitration). It sits in the PIO lane we rejected and is low threat. Worth borrowing for the write-up: its "does / does not" table for each protocol and the large-file streaming demo.
- **Candidate action, not approved:** a small HardCaml piece (a front end that emits score, or a HardCaml model in the lockstep loop) as a signal to the judges. Scope it after the protocol campaign.

## 7. Pulls from PRISM and Pinwheel (2026-11-16)

Status: **proposal, not approved.** The user asked what v3 should take from the two strong rivals. "The Verilog one" is taken to be attilio-castano's Pinwheel (Lean that generates SystemVerilog). Loom / Gremlin-Board (Amaranth) adds two small items at the end. Rival facts are self-reported (§6 and `data/raw/competitor_scan_20261115/`).

**Already at parity; say so in the write-up, don't build.**
- **Bit stuffing, Manchester and NRZI clock recovery.** PRISM has these as datapath helpers. Ours are in the score language (`SPEC_V2_SCORE.md`: windowed edge recovery at line 141, Manchester symbols at line 651).
- **CRC.** PRISM has a CRC unit; ours is the LF0 CRC.
- **Two machines coordinating.** PRISM uses two shards and semaphores; ours are threads over shared units.
- **Debugger.** Already §3 item 2.
- **On-chip CPU and PSRAM.** Still rejected (§4).

### From PRISM (breadth and authoring)

1. **Score library at PRISM's breadth (software, highest value).** PRISM lists 30 chromas; we have `lib/uart_8n1.score` and two examples. Targets, picked where stated timing is the hard part:
   - **WS2812:** pulse widths within ±150 ns. Tempo is our home ground.
   - **1-Wire:** open-drain time slots, a reset/presence window, and a sampling window.
   - **SpaceWire:** data-strobe encoding, where exactly one of two wires changes per bit. This is a good test of the timing claim.
   - **HDLC:** reuses bit stuffing plus CRC-16.
   - **QSPI:** 4 data lanes.
   - Plus **SPI target**, **I2C target**, and **JTAG and SWD with full acknowledge and turnaround**.
   - Each score gets an independent codec, an exhaustive check over all byte values, and a does / does not row (see the Loom item below).
   - **Acceptance:** every protocol Jane Street names, plus at least four from this list, compiled and checked against the reference model in lockstep.
2. **Familiar front end that emits score.** PRISM's real advantage is that a protocol is written in Verilog and compiled by Yosys, which judges already know. Two options, in order:
   - **(a) HardCaml front end** (moved here from §6). A small OCaml/HardCaml DSL that emits `.score`, or a HardCaml model of one line in the lockstep loop. Jane Street wrote HardCaml, and PRISM's author has only said he is "considering" a HardCaml bridge, so being there first is the point. Scope: one protocol end to end.
   - **(b) A Verilog-FSM importer.** Read a Yosys-synthesised FSM and emit score. Probably too large; record it as rejected unless (a) proves cheap.
3. **Logic analyser and waveform generator as named "personalities".** PRISM lists both. We already have the beat-rate capture (§2 item 2) and output tables. Package them as library scores with a host script and a figure. This is cheap breadth.

### From Pinwheel (verification method and presentation)

4. **One compiled-program refinement proof (formal, local tools).** Pinwheel proves compiled programs produce the protocol trace. Our cheap equivalent:
   - Run SymbiYosys/Yosys bounded model checking on the RTL with the compiled UART-transmit program loaded and a **symbolic** payload byte.
   - Assert that the pin trace equals the score codec's trace for every byte, at stated beat times.
   - Then do one input-reacting program (I2C acknowledge, or UART receive with a symbolic start offset inside its window).
   - **Tooling:** OSS CAD Suite is local (memory note). This turns "lockstep on tested cases" into "all inputs, bounded depth" for named programs.
   - **Acceptance:** proofs pass; a planted mutant in the program (§2 item 7) fails them.
5. **Evidence-kind acceptance report.** This extends §2 item 9. A single table: claim → evidence kind (proved / model-checked / exhaustive on model / lockstep RTL / gate-level / STA / hardware) → file and revision → stated assumptions. The assumptions are input synchroniser latency, clock tolerance and the configuration-write spacing rule (D24). Pinwheel's credibility comes from never letting one kind of check stand in for another; AGENTS.md already requires this, so the work is presentation.
6. **Program-load contract.** Pinwheel has an atomic loader: staging, validation, commit, and busy-write rejection. Our configuration passes through mixed values if a field is written while in use (SPEC_V2 §1). For v3 software:
   - The host loader refuses writes to an armed or running line.
   - The model flags any such write as a contract violation.
   - The contract is written down in SPEC.
   - Double-buffering the 2,084 configuration bits in RTL is **rejected** for area. Re-check this only if §3a has room left.
7. **Explorer page.** Pinwheel's offline HTML explorer follows one program from source to pins, with waveforms and evidence links. For the write-up: one score → compiled program → lockstep waveform → certificate → STA, with links. Build it late, from existing artefacts.

### From Loom / Gremlin-Board (small)

8. **Does / does not table** for each protocol in the write-up. It makes the claims credible.
9. **Exhaustive single-instruction sweep.** Every instruction encoding (or every move/guard combination, if enumerable) run on the model and the RTL, alongside random lockstep. Check whether the encoding space is small enough first. Also a large-file streaming demo through each score on the model.

### Suggested order for §7

Items 1 and 5 first (breadth and presentation are where PRISM and Pinwheel lead), then 4, 2a, 6, 3, 8, 9 and 7. None needs RTL; the r4b fallback rule is unchanged.
