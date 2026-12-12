# Score failure and speed iteration

User authorizes testing Score failure modes and speeds and autonomously implementing necessary changes after each iteration. Speed means reliable protocol rate at the fixed60MHz chip clock; compiler wall time and host-link throughput are separate quantities. No new hardware clock, instruction encoding or tapeout commitment.

Baseline: HEAD e8f669f plus pre-existing dirty Score/scorec work, preserved as153-file `data/raw/score_speed_20261115T2045/baseline_source.tgz` and manifest/diff. **429 tests passed**,580.39s, before changes (score, scorec, transcribe, host2); XML/log/result beside snapshot. Since snapshot only externally-owned RTL `src/{project,md2_acc,md2_lfsr}.v` changed; preserve. Use frozen baseline RTL for claims about qualified r4b, label current-RTL functional checks separately.

## Iterations and ownership

1. Correctness gates before speed: parent owns `plan.py`, `report.py`, new `test_rate_guards.py`. Red tests reproduced a30MHz I2C program with dispatch tapT2=MOD disabled and a false "fastest rate that fits" claim. Reject unrepresentable/collapsed tap phases and label burst-only bounds honestly.
2. Mixed-width mailbox: Luna `mailbox_width_fix` owns `tx.py` and new `test_mailbox_widths.py`. Reproducedu5/u8 fields sharing finalSH0CFG: wanted21/166, got10/152 plus framing violation. RuntimeCFG must precedeLD becauseD31 consumes old config. Preserve homogeneousu8 fast path, parity/invert/narrowMSB work.
3. I2C raw target timing: Sol-low `i2c_hold_implementation` owns `bus.py`, `test_lang_ext_compiled.py`, new `test_i2c_hold_speed.py`. Existing target SDA changes4cycles afterSCLfall instead of18cycles/300ns. PreserveFOLLOW and static proofs; proposed old/new symbol drive + phase-delayedOE, with stoppedclock/stretch/abort/setup regression. Change known-gap test to requirePASS oncefixed. After correctness, evaluate moving controller dispatch fromTAP2 tosample/holdTAP1 for a longer handler budget, verifying snapshots and every transaction path.
4. Parent owns new `code/tests/score_rtl/` and speed benchmark tooling: actualScore compilation, realSPI host loads, independent decode/readback, positive/fault cases at nominal and near-limit rates. Preserve per-iteration before/after rates, images/source hashes and failures. Model-checker ceilings are not simulated maxima.
5. Integrate fixes, run targeted red/green and full regression, verify selected compiled programs against RTL/model (and routed gates if suitable within budget), independent final review. Fix accepted findings and rerun affected checks. Stop when the observed gain is verified and remaining limits are identified; don't silently remove checks to raise rates.

## Acceptance and boundaries

- Exact decoded bytes/CRC/status, output enables and zero unexpected LATE/OVR/TAPMISS/STARVED/CONFLICT/MEMHAZ; no skip-as-pass.
- Malformed framing/CRC, clock-error boundaries, NACK/stretch/abort/restart, wrongaddress, variablewidth, exhaustedbuffers and impossible-clock rejection proportionately covered; explicitly unsupported language features remain refused.
- Require physical raw-pin timing for I2Chold, not the idealized codec bus; measured values classified model/RTL/STA/hardware accurately.
- Qualified r4b remains physically separate from later user RTL changes. No PNR claim without fresh flow.
- New authorized pod kv4n1bj0al3nw5 created16Nov09:48:51UTC,CPU5/16vCPU/32GB,EU-RO-1,$0.56/h from live catalog/readback, volume tjy64mfk8b. Prior recorded v2compute$15.9944/$25 (storageexcluded, estimate). User subsequently stopped local test/sim runs; confirmed none remain. All verification now remote. Archive/download/hash verify and stop/read back the new pod before handoff.
- Preserve unrelated work. One owner per file, root owns STATUS. No push/merge/submission. Helpers/results currently uncommitted.

## Current checkpoint

**Completed 16Nov10:46:01UTC.** All **105/105** selected RTL/gate/three-corner SDF runs and **460/460** software tests passed. Exact3.75MHz SCL periods confirmed across all five modes; minimum raw target OE hold21cycles/350ns nominal.29,217,025-byte remote bundle SHA256 `eaa6d339ef418a8583a45f00cda3816f9d772a12e9c87ce000ab96c8c8e404b1` downloaded; all2,072 embedded hashes verified. New pod kv4n1bj0al3nw5 stopped/fresh EXITED; estimated new compute$0.5335, recorded total$16.5279/$25, storage excluded. Access token rotated locally and in stopped pod after diagnostic exposure; no credential values in evidence bundle. Final report `data/processed/score_speed_20261116/report.md`. No outstanding task failure; later paragraphs retain intermediate history.

16Nov10:17UTC: final software regression **460/460 passed** remotely with zero failing/error/skipped XML cases and no input changes. Local integrated run was stopped on user instruction; its log/interruption record retained. Remote r1 failed11 tests only because the snapshot omitted3 MAS example files; corrected r2 passed454/454; r3 includes six new input-turnaround tests and passes460/460.

All16 initial and3 extra cases pass RTL/gates; SDF typ/slow/fast still running. New source3 adds2 high-rate I2C cases (plain/stretch), model preflight2/2 passed, RTL/gates/SDF in progress. Three immutable source archives remain distinct:206/216/216 files. Current compiler and regression inputs are identical between source2/source3; only scenario/benchmark tools and docs differ (`source_lineage_r2.json`). Current compiler regenerates all16 first-matrix images/assembly byte-for-byte (`current_image_identity.json`).

Before/after rate sweep now42 points: baseline21pass/17compile-reject/4runtime-fail; current30pass/12reject/**0runtime failures**, unchanged source hashes. Actual non-stretched SCL periods at3.75MHz are16cycles,27 measured intervals;3.8MHz is rejected. This improves the original2MHz tested bound by87.5% under the same fixed60MHz model/peer assumptions; non-standard I2C stress, not board compliance. SPI original-edge Score passes60/7MHz, rejects9/10MHz with E-TIME-IO; explicit later-sampling Score passes10MHz. The latter is an explicit sample choice, not a silent compiler change. Report requested/quantized sample positions and host throughput limits.

Independent review found/fixed wide-first loop entry and disclosed SRAM preinitialization. New Sol-low review confirmed four-cycle turnaround argument and conservativefloor(T/INC), with no confirmed defect; static-only scope recorded in `independent_io_review.txt`. Next: complete all105 selected simulator runs, derive raw hold/wire-period checks, archive/hash verify all remote evidence, stop pod, write final report/current handoff. No further implementation change required by current evidence.
