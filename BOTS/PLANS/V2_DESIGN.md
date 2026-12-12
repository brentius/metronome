# Metronome v2.0: design baseline

Status: approved as the v2.0 baseline (U4), revised 2026-11-11 after the independent review (`V2_REVIEW_2026-11-11.md`). Section 12 maps each review finding to its resolution. Nothing in this document is implemented, synthesized or simulated. Numbers about v1.0 are measured and cited; numbers about v2 are estimates or calculations and say so.

Read with: `wiki/SPEC.md` (v1 semantics), `wiki/ISA_TABLES.md`, `BOTS/PLANS/DECISIONS.md`, `data/raw/metronome_v1.0/README.md`.

## 1. What v2 is for

v1.0 proved the machine: programs run on the wire's bit clock, timing does not depend on the code path, and violations raise flags. But a protocol on v1.0 is a page of hand-written assembly, so "reprogrammable" is only true for someone who knows the instruction set.

**v2 moves the centre of the project from the instruction set to a protocol description.** A user writes one short description of a protocol: its wires, its clock, its line code, its frames and who drives each part. From that single file the toolchain produces the chip image, a reference encoder and decoder, a test bench, a host library and a timing report. A protocol nobody has seen before gets exactly the same treatment as Ethernet.

The hardware changes in v2 exist to make descriptions compile well. They are not a new machine.

### Goals

1. Any protocol inside the envelope (section 8) can be written as a description, with no assembly.
2. One description serves both ends of a link: the chip can play either role, and the test bench plays the other.
3. 10 Mbit Ethernet transmit and receive run concurrently, with at least two cycles of slack per bit.
4. The slow corner closes at 60 MHz.
5. Standard-cell area stays at or below the v1.0 limit, and the v1.0 floorplan and macro set are reused.
6. After the RTL is frozen, new protocols are added by description only, and the write-up lists them.

### Non-goals

- Speeds above about 10 Mbit, analog signalling, wide parallel buses.
- A description language that can express arbitrary computation. Odd behaviour drops to inline assembly (section 5.6).

### Anti-goals

- A per-bit datapath that is hardwired for one framing style. Every per-bit action must remain an ordinary instruction.
- Hardware added for a single protocol.
- Breaking the v1.0 timing contract (SPEC 10). It is the part of the project with the strongest evidence.

## 2. What v1.0 taught us

| Finding | Evidence | Consequence for v2 |
|---|---|---|
| Mapped standard-cell area must stay at or below about 300k µm² on three routing layers | `STATUS.md`; v1.0 synthesized 287.8k µm² (D17), routed at 356k µm² | Every addition must be paid for |
| Configuration held in flops is a large share of the area; latches were estimated to save 55k µm² | D16 (estimated, not built; repriced to about 38k in section 4.7) | Section 4.7 |
| Slow-corner setup fails by 0.42 ns. The path is program SRAM clock-to-out (about 5.5 ns) plus decode in the same cycle | `data/raw/metronome_v1.0/README.md` (post-route STA) | Section 4.6 |
| An Ethernet bit allows 4 instructions and the hand-written loops use 3 or 4. Receive was never written | `wiki/VERIFICATION.md` section 4 | Section 4.4 |
| One condition per instruction and one shared immediate force extra instructions and tricks (a scratch register holding the constant 2) | D3; `code/host/examples/eth_tx.mas` | Sections 4.2 and 4.5 |
| Destination ports are 63 of 64 used, guards 60 of 64 | `wiki/ISA_TABLES.md` | Section 4.5 |
| Only controllers exist. No protocol follows a clock driven by the other side | `code/host/examples/` | Section 4.1 |
| The machine description as single source, lockstep against the model, and the static check all worked | Regression in `STATUS.md` | Keep all three unchanged in kind |

## 3. The system in layers

```
  protocol description  (one file per protocol; section 5)
        |
        |  compiler
        v
  beat-level program    (what happens on each beat; the unit of meaning)
        |
        |  code generator and unit allocator
        v
  assembly + configuration directives   (.mas, as in v1.0)
        |
        |  assembler, static timing check   (exist; retargeted)
        v
  chip image  ---->  Metronome v2 machine   (section 4)

  The same description also yields:
    reference codec      encode and decode frames to waveforms, in Python
    test bench           the opposite role, as stimulus and checker
    host library         send and receive frames by field name
    timing report        cycles used per beat, and the fastest rate that fits
    waveform diagrams    for the write-up
```

The compiler emits assembly in the v1 style, so its output can be read and checked by hand.

**What is reused is the method, not the machine.** The machine description as single source, the assembler and static check, the cycle-level model, lockstep against the RTL and the formal unit contracts all carry over as a way of working. The machine itself changes in SPEC sections 3 to 6 and 10 (lines and threads, streams, the pipeline, 4-bit symbols, new triggers, follower mode), so the specification, model, assembler ports, static-check bound, RTL and every proof are redone for v2. v1.0 programs do not run unchanged: `eth_tx.mas` relies on four instructions per bit with the engine free at t+n+2, and v2 frees it one cycle later.

## 4. The machine

Kept from v1.0 without change in kind: beat generators with tapped phase and windowed edge re-alignment, loop-free bursts, staged outputs committed on the beat, sticky `LATE`, `OVR`, `CONFLICT` and `MEMHAZ` flags, round-robin dispatch, two cores with a 256 x 64 program SRAM each, a 512 x 32 data SRAM, the move-only instruction, the SPI host link, the pin map (D8) and the floorplan (D13).

### 4.1 Lines replace per-engine pin state

In v1.0 each of six engines owns a staged symbol, capture bits, two pin selects and two input tables, and each beat generator is separate. In v2 these are bundled.

A **line** (x4) is a beat generator plus everything that happens on its beat: the pins it samples, its input symbol, and its staged and committed output symbol. A **thread** (x6, the v1 engine) is a program counter, a trigger and two watchers, bound to one line. Ports named `L.*` refer to the thread's line. Several threads may share a line, for example a per-bit thread and a timeout thread.

This matches the description format: one group of wires with one clock is one line. It also removes two engines' worth of pin state.

New on the beat generator: **follower mode.** The beat boundary is an accepted edge on a chosen pin. This is what target roles need (SPI target, I2C target, any protocol where the other side drives the clock).

- **Tap 0 can be an edge.** A second edge select, normally the opposite polarity of the clock pin, can drive tap 0 in place of a phase threshold. An SPI target then commits its output on one clock edge and captures on the other, at whatever rate the controller runs. Taps 1 and 2 still count cycles from the boundary. Without this, a target would only work at a clock period configured in advance.
- **Missing clock.** A phase wrap with no edge produces no boundary and clears `SYNC`.

**Taps fire exactly once per beat, or a flag is set.** v1.0 suppresses every tap in a cycle where an edge is accepted, and a phase jump can skip a tap or fire it twice, with no flag (`md_beatgen.v`: `adv = run & ~accept`, `tap = {3{adv}} & ...`). For a recovered clock that means a lost or repeated input bit. v2 closes this in two ways:

1. Each line keeps one fired bit per tap, cleared at the boundary. A tap fires only while its bit is clear. A boundary that arrives while an enabled tap has not fired sets the line's sticky `TAPMISS` flag, which joins the error flags behind the interrupt.
2. The toolchain proves, for every recovered-clock line, that each capture or trigger tap T lies outside the re-alignment window: either `T < WLO` and `T <= PRE`, or `T > WHI + INC` and `T > PRE`. A program it accepts cannot raise `TAPMISS` while edges arrive inside the window.

`SEG` becomes the number of taps fired so far in the beat. For taps in ascending order this equals the v1.0 definition (calculated: a tap firing in cycle c makes both visible in c+1), and it also gives edge-sourced taps a segment. SPEC v2 must define the cycle in which a tap fires and the boundary also occurs.

### 4.2 Symbols

- **Output symbol: 4 bits** (v1: 2). A description needs a data bit plus mode bits in one symbol: for I2C that is data, start, stop and idle; for SPI it is data, clock-active and chip-select.
- **Three write ports:** whole symbol, data bit only, and exclusive-or. Writing only the data bit removes the v1.0 pattern of two guarded moves and a scratch constant per bit. The exclusive-or write makes differential codes (NRZI, biphase) a single move.
- **Input symbol: 2 bits**, from two tables over the four captured samples plus one remembered bit from the previous beat. The remembered bit lets a table decode differential codes with no instruction.
- **The input symbol changes once per beat, atomically.** Samples land in working bits as the taps fire. At the line's *snapshot tap* (a 2-bit setting naming the tap that completes the sample set) the working bits, including the sample taken in that cycle, are copied to a snapshot, and the remembered bit takes table output 1 of the previous snapshot. The input symbol is a function of the snapshot and the remembered bit only. A burst triggered by the snapshot tap executes three cycles later, possibly after the next boundary, and still reads a consistent current and previous value, because neither changes until the next snapshot tap. This replaces v1.0's per-tap visibility (SPEC 10.1).
- **Write rules.** The three symbol write ports are one write group per line, so two threads writing one line in a cycle set `CONFLICT`. The exclusive-or write acts on the staged symbol. `LATE` is judged per writing thread as in v1.0: a thread is armed at its trigger and disarmed at its line's next boundary, whatever kind of trigger it has.

### 4.3 Pin tables: the fabric

Each output pin has a 5-input table over three chosen bits of its line's symbol and the 2-bit segment. Bidirectional pins have a second table for output enable. This doubles the table size of v1.0 and is paid for by section 4.7. It remains the only spatial fabric in the design, for the area reason recorded in the v1 architecture.

### 4.4 Streams

A **stream** (x2) is a unit that presents a region of the data RAM as a sequence of bits. It replaces the shifter, pointer and byte counter that every v1.0 program wired together by hand.

- Transmit side: a source port gives the current bit, and a destination port advances. The unit reloads from RAM at byte boundaries without the program's help.
- Receive side: a destination port accepts a bit, and the unit writes each completed byte to RAM.
- Status guards: `END` (length exhausted), `MARK` (the position equals a programmable mark, used for field boundaries), `BYTE` (at a byte boundary).
- Configuration: bit order, start address, length.

The per-bit action stays an ordinary instruction. A transmit bit is "stream bit to symbol, stream bit to LFSR, advance". A receive bit is "input symbol to stream, input symbol to LFSR". Each is **one instruction at every bit, including byte boundaries**.

Consequence, calculated from the pipeline in section 4.6: a one-instruction burst alone on its core ends 3 cycles after its trigger, against 6 cycles per Ethernet bit.

**Frames are RAM images.** Constant fields such as a preamble are bytes the host library places in RAM, so they cost no instructions. The program only changes behaviour at field boundaries, using `MARK`.

**Shared RAM port.** The data RAM serves one access per cycle. Priority is streams, then the raw pointer, then the host. A stream needs one access per byte, which is one per 48 cycles at Ethernet rate (calculated), so contention is light.

**Stream contract, for SPEC v2.**
- A stream holds one word of lookahead (the RAM is 32 bits wide, so one access fetches four bytes).
- A stream that reaches a byte boundary without its byte sets a sticky `STARVED` flag.
- The receive side can flush a partial byte, for frames that end off a byte boundary.
- The receive position is host-readable and gives the frame length.
- Program ports restart or rewind a stream, for retries.

**RAM size: 2 KB, decided by the owner (U9).** The data RAM stays the v1.0 `1P_512x32` macro on the D13 floorplan.

- **What it holds.** Any single frame up to the Ethernet maximum of 1518 bytes in one direction at a time, or frames up to about 1 KB each way at once. A ping is about 100 bytes and an ARP reply is 64.
- **What it does not hold.** Two maximum-size frames in flight in opposite directions at once.
- **Why 4 KB was dropped.** It does not affect the 10 Mbit goal: the bit rate comes from the clock and the per-bit instruction budget, not the RAM size. The host link tops out at 3.75 Mbit per second, so back-to-back full-size traffic cannot be sustained with either macro. The 4 KB macro (`1P_1024x32`, 416.64 x 336.46 µm from the LEF) would take about 60k µm² more of the die, raise the macros from 21.7% to about 26.7% of it, need a new floorplan, and cut the estimated logic margin from about 23k µm² to a few thousand (crude scaling of the v1.0 routing limit by free area). The owner first chose 4 KB (U8) and then reverted on these grounds (U9).

Unit counts, starting values to be set by the sizing run: 2 streams, 2 shifters (v1: 4), 3 counters (v1: 4), 1 raw pointer for tables (v1: 2), 2 LFSRs, the accumulator with 4 scratch registers, 16 flags.

### 4.5 Instructions

The 64-bit word and three moves stay. Two requirements are added, with the encoding left to the instruction-set task:

1. One instruction can guard its moves on one condition and jump on a different one. The move condition keeps its 6-bit index. The jump condition is a 5-bit index into a 32-entry subset of the guards, which uses exactly the five reserved bits of the v1.0 word. A full second 6-bit index would need 65 bits.
2. The LFSR output bit is a source port, not only a guard.

The reduced unit counts free 13 destination ports; the symbol and stream ports take about 10 of them, leaving destinations and guards each at about 60 of 64 (calculated in the review). That is tight, so the port and guard tables are drawn up before the sizing run.

### 4.6 Core pipeline

The word read from the program SRAM is registered and decoded in the following cycle. Fetch runs one word ahead and assumes the next address in sequence.

| Event | Timing |
|---|---|
| Trigger in cycle t on an idle core | `READY` visible and address presented in t+1, word at the SRAM output in t+2, first instruction executes in **t+3** (v1.0: t+2) |
| Sequential instructions | One per cycle |
| Taken jump on a non-pausing instruction | The word fetched ahead is discarded. The target executes two cycles after the jump, so one cycle is idle |
| `pause` | The thread's PC is written as in v1.0, including a jump target, at no cost. The word fetched ahead is discarded |
| Dispatch after a `pause` | Chosen in the cycle the pausing instruction executes, as in v1.0. The next thread's first instruction executes two cycles later, so one cycle is idle |

**Dispatch is not moved earlier.** Keeping bursts back to back would mean reading the pause bit from the raw SRAM output and choosing the next thread a cycle before the pausing instruction executes. Watchers and `READY` would then be sampled on older state than in v1.0. v2.0 does not do this. Watcher and `READY` sampling keep their v1.0 meaning, and the price is one idle cycle per dispatch on a shared core.

**Response bound (calculated; SPEC v2 derives it and the model confirms it).** From trigger to a thread's last instruction is at most `n + 2 + sum over the other threads on the core of (their longest burst + 1)` cycles, where n is the thread's own burst length. Alone on a core, a one-instruction burst ends at t+3.

**Consequence for Ethernet.** At 6 cycles per bit, a one-instruction burst alone on a core ends at t+3, three cycles before the commit. Sharing the core with one other one-instruction thread gives t+5 in the worst case, which still commits but leaves no margin. So 10 Mbit transmit and receive take one core each, which is what the two cores are for.

This removes the SRAM clock-to-out (about 5.5 ns at the slow corner) from the decode path. The v1.0 critical path is about 11 ns of move-bus logic after it, so the slow corner is expected to close, but that is an estimate until placed and routed. Two new paths need checking: instruction register to next address to SRAM address setup, and instruction register through guard evaluation to the discard decision. The extra cycle is affordable only because of section 4.4.

### 4.7 Configuration in latches

All write-only configuration (beat generator parameters, line tables, pin tables, LFSR polynomials, thread settings) moves from flops to latch arrays written by the host. Another entrant's published layout uses latch configuration memories, which suggests the flow tolerates them; this is not verified here.

**Cells** (areas read from `build/pdk/sg13cmos5l_stdcell_typ_1p20V_25C.lib`, 2026-11-11):

| Cell | Role | Area, µm² |
|---|---|---|
| `sg13cmos5l_dfrbpq_1` | The flop used today | 48.99 |
| `sg13cmos5l_dlhrq_1` | Latch with reset (pins D, GATE, RESET_B, Q) | 27.22 |
| `sg13cmos5l_dlhq_1` | Latch without reset | 30.84 |
| `sg13cmos5l_lgcp_1` | Clock gate, one per byte-wide write group | 27.22 |

**Reset.** The resettable latch is the smaller of the two, so v2 uses it. Configuration clears to 0 on reset exactly as SPEC v1 section 1 requires, and the competition's known-state rule is met without extra gating flops. The reset to the latches is asynchronous and must be released synchronously.

**Saving.** Per bit: about 49 (flop) plus about 10 of write-enable logic (the review's estimate, from a sizing log that is not in this checkout) minus 27 (latch), so about 32 µm². Over about 1,460 bits that is about 46k, less about 5k for roughly 180 clock gates: **about -38k µm², in a range of -35k to -41k** (calculated, with one estimated term). The earlier figure of 55k was too high.

**Flow rules.** These follow from the review and are requirements on the RTL:
- Latches and clock gates are instantiated as library cells inside one wrapper module, with a behavioural model for RTL simulation. Inferred latches are not used: the LibreLane lint step is reported to reject them by default (from its documentation, not verified here).
- Write strobes come only from clock-gate cells, never from decoded address logic, so a glitch cannot corrupt configuration.
- The gated nets are clock nets, so they add clock routing on a die that is short of routing layers. The sizing run must measure this.
- Hold at the latch's closing edge is a half-cycle check.
- Zero-delay gate-level simulation cannot show a write-enable race, so the configuration write path gets a gate-level run with back-annotated delays.

**Why not SRAM for configuration.** The competition's remark that SRAM beats flops is about instruction memory, and v1.0 already follows it: 49,152 of about 51,400 stored bits are in SRAM (calculated: three macros against 2,266 flops). The remaining configuration, about 1,460 bits (calculated from the SPEC field widths), is read in parallel on every cycle: four beat generators compare their taps, and every pin table is evaluated, each clock. An SRAM delivers one word per cycle, so serving several lines from one macro would mean taking turns, and a turn every 2 to 4 cycles is coarser than Ethernet's 3-cycle half-bit. Small macros are also less dense: 5.7 µm² per bit for 256x64 but 12.3 for 64x64 (calculated from LEF footprints). One thing can move: watcher handler addresses (96 bits) can become fixed vector slots in program memory, at the cost of one jump when a watcher fires.

### 4.8 Area ledger

All figures are estimates until the sizing run. Baseline 287.8k µm² (v1.0, synthesized).

| Change | Estimate, µm² |
|---|---|
| Configuration to latches (section 4.7) | -38k |
| Lines replace per-engine pin state | -5k |
| Fewer shifters, counters and pointers | -8k |
| Two streams, each with a lookahead word and a request state machine | +10k |
| 4-bit symbols and 5-input pin tables, including the wider table multiplexers | +15k |
| Instruction registers and the fetch-ahead PC in both cores | +10k |
| Input snapshot and remembered bit, follower mode, fired bits | +5k |
| **Net** | **about -11k, to about 277k** |

The margin to the 300k limit is about 23k µm², roughly half of what the first version of this ledger claimed.
**v2 depends on the latch saving.** Without it the same ledger gives about 315k µm², over the limit. If the saving does not appear, the v1.0 reserves in D16 apply (three lines, four threads), and the pin tables stay at four inputs.

**Sizing-run update (2026-11-12, build step 1; D23).** Synthesized estimates (Yosys 0.70+190, typical library, hierarchical, pre-placement). Evidence and logs: `sim/numerics/v2_sizing/{LATCH,STREAM,CORE}_SIZING.md`.

- **Configuration is 2,048 bits, not 1,460.** The 1,460 figure was v1's inventory. The v2 inventory (`code/md2/machine.py` `CONFIG_BITS`) adds the doubled pin and input tables (+588 bits in total), follower-mode edge select and snapshot tap, and the stream configuration.
- **Latch bank, measured:** 2,048 bits = 66.3k µm² (32.4 µm² per bit: latch 27.2, clock gate 3.4, decode and write flops 1.8). The same bank in `dfrbpq` flops with `mux2` enables is 140.9k.
  - v1 stored 1,460 bits at an estimated 59 to 69 µm² per bit, which is 86k to 100k. Replacing that, and storing the 588 new bits, costs **about -20k to -34k µm²** against v1. This line replaces both "-38k" and the storage share of "+15k".
- **Stream, measured:** 7.8k µm² and 81 flops each, so **+15.6k for two** (ledger +10k). The 32-bit lookahead word is 32 of the 81 flops.
- **Pipelined core, measured:** +3.1k per core against v1 `md_core`, so **+6.3k for both** (ledger +10k). The thread slices are 0.9k each. ABC slow-corner logic depth is at most 4.7 ns inside the core, and the IR replaces the SRAM's 5.5 ns clock-to-out on the move-bus path. Both are estimates, not STA results.
- **Revised net (estimate):** latches and tables -20k to -34k, lines -5k, fewer units -8k, streams +15.6k, table multiplexers about +8k, IR +6.3k, snapshot and follower +5k. That is **-12k to +2k, giving about 276k to 290k**: a margin of 10k to 24k to the 300k limit.
  - The margin is thinner than the ledger above claimed. Available cuts, in order: watcher handler addresses to vector slots (-96 bits, about -3k), a shared stream lookahead, then the D16 reserves.
  - The physical acceptance of `lgcp_1` and `dlhrq_1` by the Tiny Tapeout flow is measured separately, on branch `sizing/latch-bank-20261112`.

## 5. The protocol description

Working name for a description file: a *score*. The grammar below is illustrative. Fixing it is the first task of stage 1, and it should reuse the assembler's directive parser and expression evaluator.

### 5.1 Sections of a description

| Section | Says | Compiles to |
|---|---|---|
| `roles` | The two ends of the link | Which half of each frame the chip drives |
| `wire` | Name, drive type (push-pull, open-drain), idle level | Pin and output-enable tables |
| `clock` | Rate, and for each role whether the beat is generated, started by an edge, recovered from edges, or followed from a clock wire | Beat generator settings, taps, window |
| `symbols` | Each symbol's waveform per wire across the segments, and how the receiver recognises it | Pin tables and input tables |
| `bits` | Bit order, differential coding, stuffing rule | Per-bit instruction templates |
| `frame` | Fields in order: constants, raw symbols, integers, byte runs, CRC, parity. Each field may name the role that drives it | Stream layout, marks, the burst program |
| `exchange` | Who sends what, replies, timeouts, retries, match conditions | Thread state machines and watchers |
| `param` | Values the host can set at run time | A map from names to host writes |

### 5.2 Example: Ethernet in a description

```
protocol ethernet_10baset
roles    station, peer
wire tx  out, idle low
wire rx  in

clock 10 MHz
  tx: generated
  rx: recovered from rx edges, window 33%..67%

symbols                        ; two segments, split at 50%
  0      tx: high low          rx: low  at 83%      ; the sample lies after the window (section 4.1)
  1      tx: low  high         rx: high at 83%
  idle   tx: low               rx: no edge in beat
  tpidl  tx: high

bits lsb first

frame packet
  preamble  const 55 55 55 55 55 55 55 D5
  body      bytes until idle
  fcs       crc32 ethernet over body
  end       tpidl x3, idle
```

### 5.3 Example: an invented protocol

A single shared wire, self-clocked, with a turn-around slot. It exists only to show features no standard demo covers together.

```
protocol tether
roles    host, node
wire d   open-drain, idle high

clock 500 kHz
  host: generated
  node: recovered from d edges, window 30%..70%

symbols
  low    d: low
  high   d: high
  mark   d: low low high low     ; never produced by data: start of frame

bits  msb first, differential, stuff after 5 equal

frame request by host
  start    mark x2
  addr     u8
  len      u8
  payload  bytes[len]
  check    crc8 poly 0x07 over addr..payload
  ack      bit 0 by node         ; the node drives this slot

param address u8

exchange
  host: send request; retry 3 unless ack within 2 beats
  node: on request where addr == address: keep payload, ack
```

### 5.4 Meaning

A description denotes, for each role, a mapping between frame values and a sequence of symbols per beat, and between symbols and waveforms. The **reference codec** is a direct Python implementation of that mapping. It is the definition of correctness for the compiler, and for a custom protocol it is the specification.

### 5.5 Stages of the format

| Stage | Covers | Protocols it unlocks |
|---|---|---|
| 1 | `wire`, `clock`, `symbols`, `bits`, `frame`, `param`. One sender per frame | UART, SPI controller, Ethernet transmit and receive, WS2812 |
| 2 | `roles`, fields driven by the other role, follower clocks | I2C both roles, SPI target, 1-Wire, the invented protocol |
| 3 | `exchange`: replies, timeouts, retries, match conditions, read-back while driving | CAN arbitration, low-speed USB handshakes |

### 5.6 Escape hatches

A field or an exchange step may be written as inline assembly. A whole protocol may be plain assembly, as in v1.0. Both remain under the static timing check. Nothing in the envelope should be unreachable just because the format lacks a word for it.

## 6. Verification

The v1.0 structure stays. The description adds one link at the top.

| Link | Checked by | Status |
|---|---|---|
| Standard to description | The reference codec against the existing independent checkers (`code/tests/protocols/`) and library CRCs | New |
| Description to compiled program | The compiled image runs on the cycle-level model; the pins are decoded by the reference codec; frames are random | New |
| Program timing | Static check, with the sticky flags as runtime witness | Exists |
| Model to RTL to gates | Lockstep on every pin, every cycle | Exists |

For a custom protocol the first link is empty, because the description is the specification. The other three apply unchanged.

The reference codec and the compiler are two implementations of the format's meaning. They only check each other if they are written independently, so they should be built by different authors from the written format specification, not from each other's code.

Because the test bench is the opposite role generated from the same description, two more checks come free: the chip against its generated peer, and the chip against itself in loopback with one role per thread.

Stretch, carried from v1: extract each compiled program as a state machine over beats and compare it with the description by exhaustive search.

## 7. Demonstration

1. **Port.** UART, the SPI controller and Ethernet transmit are rewritten as descriptions. The generated programs must pass the existing independent checkers, and their instruction counts are compared with the hand-written versions.
2. **New from descriptions only.** I2C in both roles, then Ethernet receive. I2C comes first because the competition names UART, SPI and I2C as the starting set and v1.0 has no I2C.
3. **Custom.** The invented protocol, both roles, in loopback on the model, the RTL and the gate-level netlist.
4. **Freeze.** The RTL commit is tagged. Every protocol added afterwards is listed in the write-up as evidence of the judging criterion.

## 8. The envelope

Calculated from the design, not simulated.

- Bit rate: up to 10 Mbit at 60 MHz, with a one-instruction burst ending 3 cycles after its trigger, alone on its core.
- Reaction time: from an input snapshot to an output on the wire is at least 4 cycles plus the wait for the next boundary. A protocol that must answer within the same bit (CAN arbitration, an I2C acknowledge) therefore runs well below 10 Mbit. CAN at 1 Mbit has 60 cycles per bit.
- Stuffing costs more than one instruction per bit, so stuffed protocols do not reach 10 Mbit.
- Host link: at most clock/16, 3.75 Mbit per second raw (SPEC 9). That is below the Ethernet line rate, so received frames are buffered in RAM and read afterwards, not streamed.
- Line code: 16 symbols per line, four segments per beat. Finer structure is handled by making the beat a time slot.
- Clock: generated, edge-started, recovered or followed. A followed clock is limited by the path from the other side's edge to our output: two to three cycles of synchroniser, one to commit, plus about 10 ns of pad delay (Tiny Tapeout estimate). That is roughly 5 cycles, so target roles top out at a few MHz (estimated).
- Integrity and framing: any CRC up to 32 bits, parity, stuffing after any run length, frames up to the data RAM size (2 KB shared by all streams).
- Concurrency: four lines and six threads.
- Outside: multi-level signalling, more than four data wires changing per beat, frames larger than the RAM.

## 9. Risks

| Risk | First measurement | Fallback |
|---|---|---|
| Latch configuration breaks lint, clock-tree synthesis, timing analysis or the precheck | Take one real block of resettable latches and clock gates through the full LibreLane flow (lint, clock tree, timing), not only through Yosys | Keep flops; apply the D16 reserves |
| The pipeline register does not close the slow corner, or a new path (section 4.6) becomes critical | Place and route one core with a stub commons | Lower the clock; 40 MHz still transmits Ethernet |
| v1.0's 237 slew, 22 capacitance and 1 antenna violations at the slow corner carry over. The pipeline does not fix them | Read the same reports after the first v2 place and route | Buffering and antenna repair settings, as in the v1.0 ledger |
| Stream units cost more than estimated | Synthesize one, record area in `sim/numerics/` | One stream plus the v1 shifter path |
| Ethernet receive margin at 6 samples per bit: about 1.5 cycles (25 ns) from the mid-bit edge to the sample, before cable jitter (calculated in the review) | Jitter and duty-cycle sweep in the cycle-level model | Majority vote of two samples in the input table; document the tolerance |
| Stage 3 of the format is larger than it looks | Count compiler lines after stage 1 | Ship stages 1 and 2; write exchanges as inline assembly |
| Generated code is slower than hand-written | The port in section 7 step 1 | Peephole pass; hand-tuned templates for the two fastest protocols |
| The submission path is untested. v1.0 was hardened on a rented machine, and the rules ask for the Tiny Tapeout flow, with the custom GDS action only when the GitHub Actions 6-hour limit is hit | Run the template's GDS action on the repository once; time it | Submit through the custom GDS action with the passing precheck |

## 9a. Rules check (competition post re-read 2026-11-11, update banner 9 November)

| Rule | Status |
|---|---|
| Maximum area 8x4 tiles | v1.0 fits: hardened on the 8x4 die (1724.16 x 710.64 µm) with DRC 0, LVS clean and the precheck passing. The three macros take 266k µm², 21.7% of the die (calculated from LEF). v2 keeps the same three macros and is designed to be smaller in logic, but is unverified until the sizing run |
| "About 1K logic cells per tile" | A rough budget in the post, not a rule. The binding limit we measured is routing on three layers |
| SRAM macros allowed, including several | Yes. Three used |
| Latches, clock gating, hard macros | No restriction appears in the post |
| Clock | No target. Pick one that closes timing after place and route. v1.0 misses the slow corner at 60 MHz by 0.42 ns, so v2 must either close it or declare a lower clock. Ethernet needs 40 or 60 MHz for equal half-bits |
| Known state from `rst_n` | Met by v1.0. v2 keeps it by using resettable latches (section 4.7) |
| Starting protocols UART, SPI, I2C | I2C is missing in v1.0 |
| Controller and target roles, concurrent protocols, more Ethernet and USB work on-chip | Each is named as a plus. v2 addresses all three |
| Submission: public repo with RTL, tests, passing GDS and precheck from the Tiny Tapeout flow, architecture and instruction-set docs, toolchain with examples, verification write-up | Docs and toolchain exist for v1.0. The repository now starts from the Tiny Tapeout template with top module `tt_um_brentius_metronome`, and the default GDS path is the Tiny Tapeout GitHub Action (D18). The v1.0 port fails that flow's slow-corner check by the same 0.42 ns (D19), which the v2 pipeline is meant to fix |

## 10. Build order

This is the dependency order for the design. Milestones, gates and ownership belong to the workflow plan, and D18, U6 and U7 govern the repository and flow.

1. Port and guard tables for v2, then the sizing run: one latch block through the full LibreLane flow, one pipelined core, one stream. Outcome: confirmed or revised section 4.8.
2. v2 machine description, SPEC v2 and the Python cycle-level model. These are cheap, and every later step needs them.
3. Format stage 1 targeting the v2 model: parser, reference codec, compiler to assembly. The compiler is not built for the v1.0 machine: its backend would be thrown away, and v1.0 Ethernet transmit already sits at its instruction limit. v1.0 may serve as a cross-check for UART only.
4. v2 RTL in the template's `src/`, verified in lockstep and with formal contracts as v1.0 was. The first protocol on a pin is a UART transmitter, as the competition suggests.
5. The v1.0 examples ported to descriptions: UART, the SPI controller, Ethernet transmit.
6. Format stage 2. I2C both roles, Ethernet receive, transmit and receive together, then the invented protocol in loopback.
7. Harden through the Tiny Tapeout GitHub Action, precheck, gate-level test. Tag the RTL freeze.
8. After the freeze: protocols by description only, then format stage 3.

## 11. Decisions

**By the project owner**

- Free rein to redesign v2.0, using v1.0 as the reference.
- Add a protocol description format, and implement a protocol in it.
- Carried from U1: Ethernet first, low-speed USB as a stretch, no stream pipeline, fabric wanted.

**My calls, open to challenge**

- Keep the v1.0 skeleton, macro set, pin map and floorplan. The evidence supports them, and the physical recipe took six iterations to find.
- Lines and threads, 4-bit symbols, 5-input pin tables, two streams, follower mode, a pipelined core, latch configuration.
- The compiler emits v1-style assembly instead of binary.
- A small text format with its own parser, not YAML and not embedded Python.
- The stream unit is a commons unit with ordinary ports. It is not a chain: the per-bit action is still an instruction. The owner confirmed this reading (U4).

- U9 (2026-11-12): the data RAM stays 2 KB. The owner first chose 4 KB (U8), then reverted once it was clear the larger RAM does not affect the 10 Mbit goal.

**Calls made in resolving the review (D21), open to challenge**

- Ethernet transmit and receive take one core each. Dispatch is not moved earlier.
- Target roles with an unknown or varying clock rate are in scope for the freeze, through the edge-sourced tap.

**Left to the builder**

- The grammar, the exact v2 encoding and port list, unit counts after the sizing run, and the name of the format.

## 12. Review resolution (2026-11-11)

Subject: `V2_REVIEW_2026-11-11.md`. Each finding was checked against the source before it was accepted.

| Finding | Checked against | Resolution | Section |
|---|---|---|---|
| M1 Pipeline needs an early-dispatch rule | `md_core.v` (`fetch_addr = cont ? npc : dpc`, combinational from the executing word) | Accepted. v2.0 takes the simple pipeline: no early dispatch, one idle cycle per dispatch, v1.0 sampling of watchers and `READY`. Response bound restated. Ethernet transmit and receive get one core each | 4.6 |
| M2 Accepted edge suppresses taps silently | `md_beatgen.v` (`adv = run & ~accept`, `tap = {3{adv}} & ...`) | Accepted, and taken further than the review asked: fired bits give exactly-once taps with a sticky `TAPMISS` flag, and the toolchain proves taps lie outside the window. Ethernet example corrected | 4.1, 5.2 |
| M3 Follower mode needs a known clock period | SPEC 4 (capture only at taps) | Accepted. Tap 0 can be sourced from an edge | 4.1 |
| M4 Remembered bit has no update time | Calculated from the t+3 pipeline | Accepted, with a stronger rule than the review's: an atomic input snapshot at a named tap, and the remembered bit shifts with it | 4.2 |
| M5 Latch saving overstated; flow risks | Cell areas confirmed in the library file. The 241-multiplexer count could not be checked: its log is not in this checkout | Accepted. Saving repriced to about 38k. One addition the review did not have: the resettable latch is the smaller cell, which keeps reset-to-zero and removes the gating flops this document previously proposed. Flow rules adopted | 4.7, 4.8, 9 |
| M6 Compiling to v1.0 is throwaway | `eth_tx.mas` (3 to 4 instructions per bit against a limit of 4) | Accepted. The compiler targets the v2 model | 10 |
| M7 Reuse overstated | SPEC sections affected | Accepted. Reworded: the method is reused, the machine is not | 3 |
| m1 Encoding one bit short | `wiki/ISA_TABLES.md` (59 bits used, 5 reserved) | Accepted. 5-bit jump condition over a guard subset | 4.5 |
| m2 Stream contract | SPEC 6.1 | Accepted as SPEC v2 requirements | 4.4 |
| m3 Envelope gaps | SPEC 9 | Accepted. All three stated | 8 |
| m4 4 KB macro against the floorplan | D13 | Accepted. 2 KB kept for v2.0, confirmed by the owner (U9) after briefly choosing 4 KB (U8) | 4.4 |
| m5 Remaining v1.0 violations | `data/raw/metronome_v1.0/README.md` | Accepted. Added to the risks | 9 |
| m6 Ethernet receive margin | Calculated | Accepted. Fallback changed to a two-sample majority | 9 |
| m7 Write groups on shared lines | D4 | Accepted. One write group per line; `LATE` per thread | 4.2 |

The review's three owner questions are answered by the calls listed in section 11.

**Skeleton place-and-route outcome (2026-11-12, v2 build thread; D24, U10).** The v2 skeleton (`sim/numerics/v2_sizing/tt_v2_pnr/`: two pipelined cores, one stream, host, 307 configuration latch bits, stub commons, the v1.0 SRAM floorplan) passed the full TT flow gate on run `v2pnr_r4_20261112T0921`: slow setup +0.398 ns, hold +0.110 ns, DRC/antenna 0, LVS clean, precheck 10/10, GL 1/1 (flow-measured; evidence `data/raw/v2pnr_skeleton_20261112/`). Two requirements follow for the full v2 RTL. First, section 4.7's write path changed: the latches take data from a register loaded only on a write and open one cycle later, so configuration writes may not occur on consecutive cycles (the host's one strobe per SPI byte guarantees it), and the flow carries a matching 2-cycle SDC exception. Second, the flow needs `MAX_TRANSITION_CONSTRAINT` 1.0 ns, because the resizer's parasitic estimate missed about 5 ns of slow-corner delay on weak drivers of long nets. Area: 159.5k µm² of standard cells, of which 24.3k timing-repair buffers, beside 266.1k of macros; the skeleton is not the full design, so this does not yet confirm section 4.8.

**4.7 write-path check done for the skeleton (2026-11-12, D24 addendum).** The back-annotated gate-level run the flow rules above require passed at all three corners on run `v2pnr_r4_20261112T0921` (simulated with SDF delays; cell-to-cell wire delays up to 0.167 ns left out by the simulator; evidence `data/raw/v2pnr_skeleton_20261112/v2pnr_r4_20261112T0921/sdf/`). The full v2 netlist needs the same run.
