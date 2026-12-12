# Metronome v2 protocol campaign, 2026-11-15

Completed 2026-11-15T20:39:48Z:75/75 plus13/13 baseline and fresh OpenROAD setup/hold passed. New pod verified EXITED; archive downloaded and all hashes verified. Report `data/processed/v2_protocol_campaign_20261115/report.md`.

User objective: provision Runpod and simulate approximately ten diverse protocols, including every protocol named by Jane Street's current competition page.

Source baseline: e8f669fe9cdc6041becd9827b6f63d0f01c10873. `git diff ce37924 HEAD -- src code/rtl code/md2` is empty. Preserve all pre-existing dirty compiler, host, tests and ignore-file work. No RTL/interface changes planned.

Approach: programmable pin-level protocol scenarios on unchanged v2, run on RTL and the existing routed r4b netlist; supplemental SDF where supported. Fresh OpenROAD postroute setup/hold replay of the matching r4b native inputs at 16.667 ns; electrical, DRC/LVS and precheck results are inherited from the original qualification. Reusing the qualified routed design avoids an unnecessary full place-and-route run; RTL-only or waveform-only evidence cannot establish full protocol implementation or silicon conformance. Complex protocol subset limitations must be explicit.

Coverage: UART, SPI, I2C, low-speed USB, 10 Mbit Ethernet, JTAG, SWD, PS/2, CAN, plus two custom protocols. Jane Street page/FAQ re-read 2026-11-15, https://blog.janestreet.com/protocol-emulator-asic-competition/.

- [x] Inspect source, current instructions, rules and live resource inventory.
- [x] Create CPU5 compute pod go25bruq6613az, 16 vCPU/32 GB, EU-RO-1, $0.56/h (catalog and get-pod reads), existing volume tjy64mfk8b, pinned LibreLane3.1.0.dev4 image.
- [x] Prepare independent protocol expectations and pin-driven program loads; record seeds/rates/limits.
- [x] Restore archived r4b native inputs to container disk without modifying historical outputs; install pinned tools/PDK.
- [x] Run RTL and hardened netlist protocol cases; execute fresh three-corner OpenROAD STA; inspect failures and retain every attempt.
- [x] Independently review consequential coverage/signoff claims; correct routine issues and rerun affected checks.
- [x] Download compact complete campaign evidence, verify hashes, update STATUS/RUNPOD routing; stop created pod and verify EXITED.

Ownership: protocol_suite owns new code/tests/v2 protocol-campaign files; openroad_replay owns new code/flow/runpod/protocol_openroad.py; root owns integration, compute, all BOTS records and evidence. Neither delegate may edit existing user files or launch children.

Budget: prior recorded v2 compute approximately $15.44 of $25, excluding storage. Limit new campaign to four hours ($2.24 compute) unless independently completed sooner; root remains active and stops compute at completion. No provider-enforced monetary cap. No scheduled unattended handoff planned.

Acceptance: exact source/input hashes; nonempty simulation XML with no failures/errors/skips for claimed cases; positive and negative expectations checked independently of program stimulus; fresh OpenROAD tool logs and extracted all-corner setup/hold at fixed clock; report gaps without changing RTL to hide them. Prior DRC/LVS/precheck evidence remains inherited and labelled. Keep raw logs immutable. No submission, push or merge.

## Resume and completion commands (20:26 UTC checkpoint)

Pod go25bruq6613az remains RUNNING; full_r3 controller PID570 and three SDF runners594/595/596. RTL and zeroGL15/15 passed; typ/slow/fast each8/15 at20:24:48UTC with Ethernet next. No failures. Do not modify remote `/root/protocols_20261115` while these runners are active. Frozen campaign SHA `bcd3f9ebafbd4faecdbd78ac9802c1d5a33b0a3669f4431365205e684082ce16`; source patch `data/raw/v2_protocols_20261115T1942/tests_final_r3.tgz`.

Read-only progress: set PowerShell `$env:JSC_POD='go25bruq6613az'`, then `python code/flow/runpod/podctl.py run "/root/ttvenv/bin/python /workspace/jsc/upload/protocols_20261115_inspect.py" --timeout 30`. Compact JSON is in the terminal output; ignore terminal ANSI. SDF annotation is about85sec fixed overhead per testcase; expect final cases around20:36UTC. Source/model/README/runner reviews already completed; review records local raw. No active delegates remain.

After all five modes finish, require remote `/workspace/results/protocols_20261115T1942/full_r3.launches.json`, all modes15/15 and no active simulator runners. Upload local `data/raw/v2_protocols_20261115T1942/archive_campaign.py` to `jsc/upload/protocols_20261115_archive_campaign.py`, run it with `/root/ttvenv/bin/python`. It refuses unfinished/overwritten evidence; copies exact full source, logs and all input versions, excludes reproducible vvp/wave binaries, creates `/workspace/archives/protocols_20261115T1942.tgz` plus remote campaign `archive_metadata.json`.

Download metadata and new archive only, verify SHA256, extract to a NEW local directory with safe tar extraction, then verify every embedded `campaign_manifest.json` hash. Do not re-download original r4b/history. Run `summarize_campaign.py --bundle-root <extracted/protocols_20261115T1942> --output data/processed/v2_protocol_campaign_20261115`; it fails closed on XML/skips/warnings/hash disagreement and writes final report/JSON only after75/75 plus baseline13/13 and allsixSTAchecks pass. Helpers are local `data/raw/v2_protocols_20261115T1942/`. Upload them as controller inputs if needed for complete bundle.

Get fresh pod read/cost/uptime, stop ONLY this created pod with Runpod MCP, get again until EXITED, retain volume. Archive raw artifacts before stop because container disk may be lost. Update current STATUS/RUNPOD/plan index with final evidence, cost class and limitations; preserve unrelated compiler work. New source files are uncommitted; no push/merge/submit required.

Optional final rate chart is `data/processed/metronome-v2-protocol-rate-coverage.html`; tool html_preview path rejected fragments, inline preview was blocked first by browser install then20s load timeout. If showing, use T3 html_render with inline UTF8 HTML (Get-Content -Encoding UTF8 -Raw), title and height550; do not claim layout was visually verified. Rate calculations validated offline. Do not let this optional rendering delay simulation archival/stop.
