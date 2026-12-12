# RunPod flow box

## Current handoff (2026-11-19 ~20:50 UTC) - HW-verify pod EXITED

Stopped only `ee2cb09mzouzot` via MCP pod-action; a fresh get-pod read returned `status: EXITED`, volume `tjy64mfk8b` still mounted. Hard stop `scheduled-task:b796d8df-691d-49cd-b0f5-4262ce36589a` disabled (read back `enabled: false`, `nextRunAt: null`). Runner `hwv_20261119` DONE=passed 19:58:53 UTC; GL items 2/3 passed 20:47 UTC; archives in `/workspace/archives/hwv_20261119/` (compact `1b9e851f...e90b` 118 members, native `aefcfc45...7705` 934 members, gl_items23 `fb028a81...c306`), compact and GL downloaded to `data/raw/hwv_routed_20261119/` and verified. Compute about USD 1.75 (17:11:36 to ~20:50 at $0.48/h), combined USD 26.8; storage excluded.

### Pod created (2026-11-19 17:11 UTC)

User request 2026-11-19: one CPU pod for the pending v4 prototype harden and the gate-level runs of HW_VERIFY items 2 (CDC) and 3 (reset/X). Pod **`ee2cb09mzouzot`** (`jsc-hwv-20261119`) created 2026-11-19 17:11:36.385 UTC: cpu3c 16 vCPU / 32 GB, EU-RO-1, SECURE, image `ghcr.io/librelane/librelane:3.1.0.dev4`, 40 GB disk, volume `tjy64mfk8b` at `/workspace`, same start command as `x10z0mxjeuh6t5`. **$0.48/h** (list-cpu-types: cpu3c $0.03/vCPU/h, HIGH stock EU-RO-1; create read-back `cost` 0.48). Fresh per-pod token in `~/.jsc/jupyter_token_hwv_20261119` (outside repo). Prior combined compute USD 25.051405 of USD 30 cap (storage excluded). Hard stop `scheduled-task:b796d8df-691d-49cd-b0f5-4262ce36589a` once at 2026-11-20 02:40 UTC (about USD 4.56 more, USD 29.61 combined). **User extended the hard stop to 2026-11-20 09:00 UTC** (same task; about USD 7.59 for this pod if it runs to the stop, USD 32.64 combined, above the earlier USD 30 cap at the user's request). Frozen inputs `build/v4_proto/hwv-routed-20261119.tgz` SHA-256 `cf409a1a565a2a95b3e6bee9b13bbd22f9917f0e0577fadf18ed7193ef061d60`, 385 files. No other pod touched.

## Historical handoff (2026-11-18 01:30:53 UTC) ? v4 pod EXITED

Stopped only `x10z0mxjeuh6t5` through RunPod MCP. A fresh pod read confirmed EXITED with `tjy64mfk8b` still mounted at `/workspace`, and a fresh volume read returned the same 50 GB volume. Stop readback 01:30:53 UTC. Both scheduled tasks were disabled and independently read back with `nextRunAt=null`.

- Backup closeout `scheduled-task:command:mcp:58322f97-298b-4638-9b88-ed95a53b2606:schedule-task:jsc-v4-closeout-check-20261118`.
- Hard stop `scheduled-task:0dd3c73e-dd57-4c71-851b-31129ddfa58f`.

Pod compute estimate uses creation 2026-11-17 19:33:08.938 UTC through exit readback at $0.48/h. That is $2.861875 for this pod, and $25.051405 combined with the prior $22.18953, below the $30 compute cap. Storage is excluded. Exact lifecycle response in `data/raw/v4_layout_closeout_20261118/pod_closeout.json`.

The qualified design `v4feature45_20261117_central` passed precheck and gate smoke. The routed regression audit counted 214 passing cases, including a 4-mode Score rerun after supplying the missing spec fixture. The earlier Score failure remains in the controller output and archive.

Retained volume archive directory `/workspace/archives/v4_layout_closeout_20261118/`. Native `native.tgz` SHA-256 `e5e0d03be10acb813ae2fbb09813829cd0d85ec1a55bfffc00dee89fb4d32038` with 4,728 verified members. Compact `physical.tgz` SHA-256 `56530691b01b85959d5bc5c874ce3d0474a337a8842ed6cee5e700bdb8d2dc6f` with 87 verified members. Compact `regression.tgz` SHA-256 `c9aeee970b50767a4ff36fc229133a35a76979e8bcccdf56b283a6750e829340` with 743 verified members. Both compact archives were downloaded and all member sizes and hashes reverified locally. The native manifest, verified archive record and exact STA samples are local. [Physical and regression report](../../data/processed/v4/phase1/report.md).

## Historical handoff (2026-11-18 00:08 UTC) ? routed v4 feature verified, regression active

Pod `x10z0mxjeuh6t5` is RUNNING at $0.48/h, started 2026-11-17 19:33:08.938 UTC. Retained network volume `tjy64mfk8b` is mounted at `/workspace`. Use existing project podctl HTTPS and the profile-relative `.jsc/jupyter_token_v4split_20261117`. Prior combined compute estimate $22.18953. Estimated combined spend at 00:08 UTC is $24.39. Thread-bound hard stop `scheduled-task:0dd3c73e-dd57-4c71-851b-31129ddfa58f` was verified enabled for 08:30 UTC.

All six hardens reached terminal outcomes. Centralized 45% v4 `v4feature45_20261117_central` passed harden, extracted timing, precheck and GL. The v3 45% control passed. The 55% pair failed routing repair. The 45% split and the 3 ns repair-target feature build failed extracted slow setup. Memory guard resumed the paused 3 ns router at 21:06:05 UTC.

Native and compact physical archives are on the network volume at `/workspace/archives/v4_layout_closeout_20261118/`. `native.tgz` has 4,728 verified regular members and SHA-256 `e5e0d03be10acb813ae2fbb09813829cd0d85ec1a55bfffc00dee89fb4d32038`. `physical.tgz` has 87 verified regular members and SHA-256 `56530691b01b85959d5bc5c874ce3d0474a337a8842ed6cee5e700bdb8d2dc6f`. The compact archive and native manifest/verification record are local in `data/raw/v4_layout_closeout_20261118/`.

Routed regression PID 49593 launched 00:01 UTC. It writes `/workspace/results/v4feature45_20261117_verification/` and logs to `/workspace/jobs/v4feature45_20261117_verification.log`. Four v4 gate cases passed, and the legacy gate and SDF matrix continues. The verification driver has a 7.75-hour maximum; preserve and inspect terminal results, stop only this pod, confirm EXITED and disable the hard stop.

At 00:19:14 UTC the remaining independent regression stages switched to parallel execution. Controller PID 49865 preserved the completed four v4 and 25 legacy gate cases and adopted the existing typical-corner child 49807. The prior stage list is saved in `sequential_checkpoint.json`. The current controller log is `/workspace/jobs/v4feature45_20261117_verification_parallel.log`. The verification output directory is unchanged. Its runtime cutoff is 07:45 UTC, ahead of the 08:30 hard stop.

At 00:26 UTC Score reported 19 failed fixture loads in each mode because `wiki/SPEC_V2_SCORE.md` was absent from the uploaded test tree. The file was uploaded with matching local and remote SHA-256 `0550e14f5193af00cdc215b4c6397de2c9f9cf791a6b34fb7c6844b2c820d7be`. Rerun PID 50337 writes `score_matrix_r1/` under the regression output and logs to `/workspace/jobs/v4feature45_20261117_score_r1.log`. It reuses the qualified netlist and corner SDF files. The original Score attempt is preserved.

Archive watcher PID 50852 waits for both the main regression DONE marker and the Score rerun launch results. It then verifies the compact report archive under `/workspace/archives/v4_layout_closeout_20261118/`. Watcher log `/workspace/jobs/v4_archive_regression_closeout.log`. This watcher does not stop the pod.

Backup closeout task `scheduled-task:command:mcp:58322f97-298b-4638-9b88-ed95a53b2606:schedule-task:jsc-v4-closeout-check-20261118` is enabled and bound to the current thread, next run 2026-11-18 01:25:13 UTC. The 08:30 UTC budget stop remains enabled. Disable both after current pod EXITED readback.

## Historical handoff (2026-11-17 19:46 UTC) ? matched v4 split-bank hardens running

RunPod pod `x10z0mxjeuh6t5`, `jsc-v4-split-20261117`, was created at 19:33:08.938 UTC at $0.48/h (16-vCPU CPU3C, 32 GB, EU-RO-1) and mounts retained volume `tjy64mfk8b` at `/workspace`. The earlier pod stayed EXITED after a rejected restart. Use project podctl HTTPS with JSC_POD set to the new ID and JSC_TOKEN_FILE set to the existing profile-relative `.jsc/jupyter_token_v4split_20261117`.

Prior combined compute estimate $22.18953. Hard stop `scheduled-task:0dd3c73e-dd57-4c71-851b-31129ddfa58f` read back enabled for 2026-11-18 08:30 UTC, projecting a combined ceiling of $28.41 before storage. Stop promptly on completion and read back EXITED, retaining the volume. Controller `/workspace/jsc/v4_split_20261117/compare_cfg_split.py` started at 19:44 UTC; log `/workspace/jobs/v4split_20261117.log`. Both 55% hardens failed during post-GRT repair. Local and network copies of evidence55.tgz match SHA-256 `08bb450e4511627a1d2f3ee01d2c8ced4a537dd75c66b5f011c55e504b252918`. The 45% follow-up `v4split45_20261117` started at 19:56 UTC. A1/A2 with the centralized bank at 45%, `v4feature45_20261117_central`, started at 20:06 UTC. Its inputs match the checked local archive at SHA-256 `07607e3d1d07897a19e85be86e6fcd39a195347d3762f021e57f83bc6935f69d`. Both continue on the same pod. Controlled follow-up `v4feature_m3_20261117_central` started at 20:19 UTC with post-GRT setup repair target 3.0 ns and unchanged signoff. Feature input SHA-256 `6e3fa120daaea6ba428f48383b992390e70b51cbb160fc7c50aef4ccd40fbfb3`. Another 5% GRT derate candidate is staged and has not launched.


**21:00 UTC memory guard.** The 45% v3 split and the 3 ns feature variant were in parallel detailed routing. The pod cgroup reached 31.64 GB of its 32 GB limit with zero OOM and zero killed processes. The guard on this pod validates both OpenROAD process identities, pauses only the newer feature router (PID 37385), and resumes it when the split router (PID 33291) exits or after 20 minutes. Log `/workspace/jobs/v4_route_memory_guard.log`. Preserve the log and verify resume before any shutdown.

## Historical handoff (2026-11-17 19:17:45 UTC) ? v4 Phase 1 pod EXITED

At the user's request, stopped only `48rkyrtvzlr55o` and skipped the final archive download and verification. A fresh RunPod read confirmed EXITED and retained network volume `tjy64mfk8b`. The state of the consolidated native archive at shutdown is unconfirmed. Per-run outputs had been published under `/workspace/results/v4p1_*`. All 11 hardens have exit records. b00 and b16d55 passed Tiny Tapeout precheck.

Completion task `scheduled-task:d4a6ca04-22bc-4f42-9af4-17165b50dd3a` and hard stop `scheduled-task:e67c44cb-9e3f-463a-a1bf-cafc95d3337a` both read back disabled with `nextRunAt=null`. At $0.56/h, creation at 14:38:20.785 UTC through confirmed exit implies approximately $2.61 for this run. With the prior recorded $19.581767, the estimated combined compute spend is $22.19 of $30. Storage is excluded. [Physical results](../../data/processed/v4/phase1/report.md).

## Historical setup (2026-11-17 14:40 UTC) ? v4 Phase 1 pod started

User (2026-11-17): "do stage 1, spin up a pod - stretch the compute budget to 30". The compute cap is now **USD 30 combined** (recorded before this pod: USD 19.581767; storage is excluded). `2eg6ko0ow7y70c` refused `start` ("not enough free vcpu on the host machine") and stays EXITED and untouched. A new pod **`48rkyrtvzlr55o`** (`jsc-v4-20261117`) was created 14:38:20 UTC:
- cpu5c, 16 vCPU / 32 GB, EU-RO-1, SECURE, image `ghcr.io/librelane/librelane:3.1.0.dev4`, 40 GB disk;
- volume `tjy64mfk8b` at `/workspace`; the same start command and the same local per-pod token file;
- **USD 0.56/h**, from list-cpu-types (cpu5c USD 0.035/vCPU/h, EU-RO-1 HIGH) and the get-pod read-back (RUNNING).

Jupyter answers through podctl. A hard stop is scheduled: `scheduled-task:e67c44cb-9e3f-463a-a1bf-cafc95d3337a`, once at 2026-11-18 06:38 UTC, stopping this pod only (about USD 8.96 at 16 h, giving about USD 28.54 combined). The Phase 1 layout headroom study (V4_PLAN section 4) runs on it through a delegated agent; results go to `/workspace/results/v4p1_*`, `data/raw/v4_phase1_*` and `data/processed/v4/phase1/report.md`.

### Recovery checkpoint (2026-11-17 16:40 UTC)

Original physical delegate hit the Claude provider limit; its remote jobs survived. Fresh MCP get-pod at 16:39:48 UTC confirms `48rkyrtvzlr55o` RUNNING, USD0.56/h, uptime7257s, existing volume retained. Creation-to-observation compute is about USD1.1343; combined recorded estimate about USD20.7161/30 (calculated, not billing; storage excluded). Several experiments remain active. A replacement Sol-low recovery delegate owns completion, new raw evidence/archive/report, download/hash verification and stopping this pod only; main owns shared status/plan. Existing hard-stop schedule was freshly confirmed enabled, next run 2026-11-18 06:38 UTC. Do not stop before native `/root/work/v4p1_*` data is preserved unless the budget cutoff requires it. No successful headroom gate claimed: completed b08 has slow setup -0.961ns despite route DRC/LVS zero; ballast probes do not implement distributed latches.

### Main takeover (2026-11-17 16:57 UTC)

Recovery delegate ended incomplete at16:49; main owns completion. Reviewed controller `sim/numerics/v4_headroom/finish_campaign.py` is running as PID23360, log `/workspace/jobs/v4_finish_campaign_v2.log`, replacing the old wait-only archiver and first controller. It waits for all eleven existing runs; at05:40UTC18Nov, if needed, it suspends validated unfinished harden launchers and descendants and archives interrupted evidence. Selected native and compact-results archives receive exact member/size/SHA verification in `/workspace/archives/v4_phase1_final_20261117/`. Its DONE marker means archive verification only; collector/precheck return codes and physical gates must be audited separately. Syntax and two-member archive/mutation-rejection checks passed; Luna review issues corrected. A once-only completion check is scheduled/read back enabled for17:20UTC17Nov, task `scheduled-task:d4a6ca04-22bc-4f42-9af4-17165b50dd3a`, bound to this thread; it must reschedule while work remains, retrieve/verify final results, stop only this pod and disable both controllers after fresh EXITED. Original06:38UTC hard stop stays enabled. No final archive or pod-stop claim yet.

### Completion check (2026-11-17 17:20 UTC)

Fresh MCP read: pod48rkyrtvzlr55o RUNNING, USD0.56/h, uptime9722s. Calculated current compute USD1.5123; combined USD21.0941/30, storage excluded, not billing. Four runs remain active; process CPU ticks increased from prior observations, and three detailed-routing logs advance. b00 remains in post-GRT timing repair with no new exit record. ControllerPID23360 has current pending output and no error; final archive directory empty/DONE absent. No new hardens or delegates. Completion task `scheduled-task:d4a6ca04-22bc-4f42-9af4-17165b50dd3a` rescheduled once and freshly read enabled/nextRunAt2026-11-17T17:45:00Z. Original hard stop remains enabled for06:38UTC18Nov. Evidence `data/raw/v4_phase1_check_20261117T172030Z/`. Final preservation and shutdown remain pending.

### Completion check / baseline repair (2026-11-17 17:47 UTC)

Pod freshly read RUNNING at USD0.56/h, uptime11213s; calculated combined compute USD21.3260/30, storage excluded. b16d55 completed rc0 at17:46:13UTC; final nominal setup/hold, electrical and route/LVS/antenna metrics clean; TT precheck pending. Three hardens remain. b00 had an actual pipeline stall: OpenROAD22739 wchan=pipe_write, flow reader20870 stateT, parent20848 tt_tool --harden. Main validated process ancestry, workcwd and start identity, resumed reader and remaining stopped child20866. Log grew82844bytes in2s, OpenROAD resumed CPU/log progress. No other process or resource touched. Controller healthy, DONE absent. Next completion task rescheduled/read back18:10UTC17Nov; original hard stop remains enabled06:38UTC18Nov. Evidence `data/raw/v4_phase1_check_20261117T174636Z/`; no final preservation/shutdown claim.

### Completion check (2026-11-17 18:10 UTC)

Fresh MCP read RUNNING at USD0.56/h, uptime12693s; calculated combined compute USD21.5562/30, storage excluded. Two runs remain (b00 and b16pm1c); both OpenROAD processes running with increased CPU ticks and baseline log advancing after prior reader repair. b12 finished rc1 at17:55:05UTC, deferred slow-corner setup failure. Controller current/healthy, final archive directory empty and DONE absent. No new hardens, delegates or RTL changes. Completion task rescheduled/read back18:35UTC; original hard stop read back enabled06:38UTC18Nov. Evidence `data/raw/v4_phase1_check_20261117T181046Z/`. Preservation/verification/stop remain pending.

### Completion check (2026-11-17 18:35 UTC)

Fresh MCP read RUNNING at USD0.56/h, uptime14207s; calculated combined compute USD21.7917/30 excluding storage. Only b00 remains active, now in detailed routing (OpenROAD PID24031) after completing post-GRT timing repair. b16pm1c finished rc1 at18:31:27UTC on slow-corner setup. Controller current and no error; archive directory empty/DONE absent. No new hardens, RTL changes or delegates. Completion task rescheduled/read back19:00UTC; original hard stop remains enabled06:38UTC18Nov. Final precheck/archive/verification/shutdown pending. Latest check evidence: data/raw/v4_phase1_check_20261117T183602Z/.

### Completion check / outer-launcher repair (2026-11-17 19:03 UTC)

CAD baseline finished18:49, but its outer bash launcher20811 remained stopped(T), preventing postprocessing and exit publication. Earlier process checks missed this ancestor. Main validated its start identity546654449, exact tt_harden.sh/tag argv, process group and workcwd, then SIGCONT; real b00 rc0 published19:01:32UTC. All11 hardens now have exits. ControllerPID23360 collected11 summaries and started baseline TT precheck; final archives/DONE pending. Baseline final setup/hold/electrical/route/LVS/antenna metrics clean. Fresh pod read at19:00:42: RUNNING, USD0.56/h, uptime15730s, calculated combined USD22.0287/30 excluding storage. Next completion check rescheduled/read back19:25UTC; original06:38UTC18Nov hard stop enabled. Evidence `data/raw/v4_phase1_check_20261117T190125Z/`. No new hardens, delegates or RTL changes; preservation/verification/stop still pending.

## Historical handoff (2026-11-16 22:07 UTC): v3 complete, downloaded, pod EXITED

Physical pipeline v3r1_20261116T1655 completed21:38:57UTC with every stage passed;205 physical GL/SDF/Score/protocol XML cases pass. Software strict aggregate retains documented HDLC G6 xfail, not all-pass. D46 ns-accel-style rendering ran AFTER pipeline completion in /workspace/results/v3_render_nsaccel_r1_20261116T2205, all3PNG inspected/hash-verified. Report data/processed/v3/physical_r1_20261116/report.md; local images data/processed/v3/layout_nsaccel_r1_20261116/.

Full archive /workspace/archives/v3_complete_20261116T2205.tgz,916792328bytes,4491members, SHA2566afbb28e23e11ac975be20e9c6a1358503598955fe02c6a0318e92f6b5779a8e. Every member rehashed remotely and after local download. Source438files per tree and2488 original output hashes matched. Local raw root data/raw/v3_final_20261116T2205/ includes archive, manifest, audit, download_verification.json and pod_lifecycle.json. All originals/drafts/native states retained, no deletion.

MCP stopped ONLY2eg6ko0ow7y70c; fresh get_pod confirmed EXITED2026-11-16T22:06:57Z, network volume tjy64mfk8b still mounted/retained. Read hourly price USD0.56, last-running uptime19616s. Calculated creation-to-observed-stop new compute USD3.053867, prior recorded16.5279, combined19.581767/25; excludes storage/transition precision and is not invoiced. No new paid resource. Continuation scheduled-task:5da0fe7f-5049-4ac9-be41-0652a7f9e2b5 and hardstop scheduled-task:5e88d123-676a-48cd-8f79-8647e7eb6f33 disabled, fresh read enabled=false/nextRunAt=null. Existing side-chat progress schedule untouched.

## Historical v3 setup and authorization

User (2026-11-16): "run the check on runpod then do the layout/timing run on the same pod - same workflow: once timing fails to close then redo the RTL and rerun autonomously - when it all closes timing run DRC and if that also closes then render the layout like in ns-accel".
- **Old pod could not start.** `kv4n1bj0al3nw5` refused `start`: "There are not enough free vcpu on the host machine". It stays EXITED and untouched.
- **New pod `2eg6ko0ow7y70c`** (`jsc-v3-20261116`), created 16:39:45 UTC.
  - Hardware: cpu5c, 16 vCPU / 32 GB, EU-RO-1, image `ghcr.io/librelane/librelane:3.1.0.dev4`, 40 GB container disk.
  - Volume `tjy64mfk8b` mounted at `/workspace`, with 13 GB of its 20 GB used at start.
  - **$0.56/h** from both the catalog read (cpu5c $0.035/vCPU/h, EU-RO-1 stock HIGH) and the get-pod read.
- **Token.** This pod has a fresh per-pod Jupyter token, kept in the local `~/.jsc/jupyter_token`. The previous token is backed up beside it as `jupyter_token.prev-20261116T1640`. To resume `kv4n1bj0al3nw5`, restore the `.prev` file or refresh that pod's env.
- **Spend.** The prior recorded v2 total is $16.5279/$25. This campaign is being tracked against the remaining ~$8.47. Above that, the user is asked before continuing.
- **Inputs.** Source snapshot `data/raw/v3_runpod_20261116T1638/source.tgz`, SHA256 `6fa1116248330afebcf1a0dbf5b55440d0b48459ddc668de322470a2ad0c327c`, 438 files. Extracted to `/root/v3`.
- **Runner.** `code/flow/runpod/verify_v3_pipeline.py --part checks|physical`. OSS CAD Suite comes from `setup_oss.sh`.
- **Volume resize, 16:42 UTC (user).** `tjy64mfk8b` grew from 20 GB to **50 GB**; update-network-volume and get read back `size: 50`. Grow-only.
- **Old runs archived, then deleted (user, "backup all past runs ... delete stuff off the network disk").** `code/flow/runpod/archive_results.py` handled all 67 pre-v3 entries in `/workspace/results` (runs.log and the v3 dirs excluded).
  - It wrote `/workspace/archives/pre_v3_results_20261116.tar.gz`: 1,868,455,759 bytes, SHA256 `2656fce0b54f1f46f877c4ca031f276323321a15a0c758278f40232f54ed2ea1`.
  - Manifest `pre_v3_results_20261116.manifest.json` covers 5,146 files and 8,561,623,676 bytes. The record file is `.record.json`.
  - Every member was re-read from the archive and matched its SHA256 and size; there were no extra members. Only then were the originals deleted, at 16:49:52 UTC.
  - Volume after: results 9.1 MB, archives 5.5 GB. Existing archives are untouched.


Access-token maintenance (2026-11-16): the local project Jupyter token and stopped pod kv4n1bj0al3nw5 environment were rotated after an accidental diagnostic exposure. No credential values are in the evidence bundle. Before resuming an older stopped pod, refresh its JSC_TOKEN environment from the current local project token; do not reactivate the old value. Account/API credentials were unchanged.

## Current handoff (2026-11-16T10:46:01Z): Score campaign complete, pod stopped

New pod **kv4n1bj0al3nw5** stopped and freshly read **EXITED** after archive/download/hash verification. CPU5/16vCPU/32GB, EU-RO-1, image `ghcr.io/librelane/librelane:3.1.0.dev4`, catalog/readback $0.56/h. All 105 selected compiled-image runs and 460 software tests passed; source/limits in current STATUS and `data/processed/score_speed_20261116/report.md`. No new PNR or other-pod mutation.

Archive `/workspace/archives/score_20261116T0950.tgz`, **29217025 bytes**, SHA256 `eaa6d339ef418a8583a45f00cda3816f9d772a12e9c87ce000ab96c8c8e404b1`; downloaded and all **2072** embedded hashes verified. Exact source archives, pins/stimulus, images, logs/XML, failures and flow libraries preserved on existing **tjy64mfk8b**. Local raw root `data/raw/score_speed_20261115T2045/`.

Creation to stopped-observation estimate **$0.5335** new compute; combined recorded v2 **$16.5279/$25**. Storage excluded; not an invoice. Existing network volume retained and continues storage billing. No new scheduled controller. Local simulation/tests remain stopped.


## Historical Score setup (2026-11-16)

User-authorized Score failure/speed iteration. New pod **kv4n1bj0al3nw5**, `jsc-score-speed-20261116`,16vCPU/32GB CPU5,EU-RO-1; image `ghcr.io/librelane/librelane:3.1.0.dev4` read from prior campaign pod. Created **09:48:51UTC**; fresh get-pod confirms RUNNING, **$0.56/h**,40GB container disk, existing20GB **tjy64mfk8b** mounted `/workspace`. CPU catalog HIGH stock EU-RO-1 at$0.035/vCPU/h before creation. No other pods modified. Token protected Jupyter ready; use existing podctl for transfer, MCP exec_pod for commands. Pinned flow setup complete.

Immutable206-file `data/raw/score_speed_20261115T2045/final_source.tgz`,413881bytes,SHA256 `ae30b6d59741a08a0663662c49cd1b118c57cffd1c91eb0c3d00f29bfba434c0`; uploaded/hash checked/extracted `/root/score_20261116`. Includes current compiler/models/tests and separately frozen qualified-r4b `qualified_r4b_src`. Matrix `/workspace/results/score_20261116T0950/full_r1_{rtl,gates,typ,slow,fast}`; launcher `/workspace/jsc/flow/score_launch_20261116T0950.py`; controller `/workspace/jobs/score_full_r1_20261116T0950.log`.16 compiled-Score cases per mode; no new PNR. Prior recorded v2 estimate$15.9944/$25 before this pod, storage excluded. Archive/download/hash verify, then stop/read back this new pod before handoff.

## Current handoff (2026-11-15T20:39:48Z): protocol campaign complete, pod stopped

New pod **go25bruq6613az**, `jsc-v2-protocols-20261115`,16vCPU/32GB CPU5,EU-RO-1, image `ghcr.io/librelane/librelane:3.1.0.dev4`,40GB container disk, volume **tjy64mfk8b** mounted `/workspace`. Created19:39:46UTC at catalog/get-pod **$0.56/h**. MCP stop followed by fresh read confirmed **EXITED 2026-11-15T20:39:48Z**; compute off, existing volume retained. Other pods untouched; no new scheduled controller remains.

Full_r3 **75/75** protocol matrix passed (15 cases,RTL/GL/typ/slow/fast), fresh baseline13/13, fresh six-corner-check setup/hold STA passed at16.667ns. Exact source, XML/logs/traces and all attempts archived to `/workspace/archives/protocols_20261115T1942.tgz`, **13332228bytes**, SHA256 **272cf79cc6d9b4b505ddbb78889b8d687115bcc7dfa77aaa65dc5c8c479ce2e6**. Downloaded archive SHA and all870 embedded hashes verified in local `data/raw/v2_protocols_20261115T1942/`. Original r4b/history retained without repeat download.

Calculated new compute **$0.5577**, combined recorded v2 **$15.9944/$25**; excludes storage, not account billing/invoice. Report `data/processed/v2_protocol_campaign_20261115/report.md`; source/usage `code/tests/protocol_campaign/README.md`. Waveform playback only; SDF and endpoint limitations explicit. No new PNR, RTL change, push, merge or submission.

## Historical handoff (2026-11-13 14:42 UTC): r4b qualified, downloaded; full history on volume; pod stopped

Objective achieved for the defined gates. `metronome-v2-b-r4b_20261113T1143` completed **2026-11-13 13:55:02UTC**, `passed`, DONE present, all stages passed. Physical finished12:37:13UTC rc0; fast SDF finished13:54:48UTC. Final inspection14:23:42UTC found physical/qualifier zombies, no live physical job. Latest user direction: stop bulk download, preserve all history on network volume, download only r4b. Bulk downloader confirmed absent14:38UTC; cancelled bulk-transfer evidence/partial chunks preserved locally, no further historical-run download. No new paid resource or duplicate physical job.

Fresh native `14-openroad-stapostpnr` setup/hold slack, ns at **16.667ns**: fast **+6.328287851/+0.099946387**, slow **+2.284196008/+0.588176413**, typ **+5.584387333/+0.278692965**. Compact native reread14:28:47UTC agrees with summary. All corners slew0/cap0; route DRC0, antenna0, LVS0; actual precheck passed12:42:04UTC. TT GL1/1, full GL25/25 (16 random seeds), typ/slow/fast SDF13/13 each (4 seeds each), no failing/error/skipped cases or unexpected annotations. All477 inherited software/RTL XML tests input-hash-revalidated, no skips/errors/failures; tables passed. Luna-medium review: no objection to defined-gates pass. Fanout76/corner and Magic222 extraction feedback remain separate non-gate diagnostics.

Source **ce37924d8738b1185fe2d40da9246ee548ab9b79**, source archive SHA256 `0a6c7f3e254a9009d718b31235146f345acab176f29d327e331cda4c7dc7446b`;310 inputs revalidated at launch. r4b upsizes `_20614_` nor2b_1->nor2b_2 and `_20616_` nor2_1->nor2_2 from r3/04-openroad-resizertimingpostgrt, then DPL/GRT/downstream gates; final cells verified. Retains setup6ns/slew60%/cap50%/wire100um. RTL/SDC/pins/8x4/IHP unchanged. LibreLane3.1.0.dev4/TT9d13ff3e/PDK89d42ee6. Driver SHA256 `db805e496e55fbe0f0aa91b58b90ee65eeef382946c41eb7c3a94c70817f9612`. r3 failed only16 slow slew pins; r4/r4a infrastructure attempts preserved.

**All history preserved on retained volume `tjy64mfk8b`**, `/workspace/archives/v2_all_attempts_success_20261113T1426Z.tgz`:2978863591bytes, SHA256 `a84e0b7c654445a6acc4ed93892cf0eee47b494839dbca446e9f3db00a149020`,5657 files. Includes all original/initial/r2/preflight/final/b/b-r2/r3/qext/r4* result trees, matching job logs/manifests/source/driver inputs, complete native work and frozen repo. Full archive stays volume-only per latest user direction; remote metadata read back, no local full retrieval claimed.

**Only r4b bundle downloaded** via podctl get: `data/raw/r4b_only_20261113T1438/r4b_only_20261113T1438.tgz`, **492670609 bytes**, SHA256 **`8aad5c26b9066409c25d63e2380499d61d513ad1e18aa425e02def1e92738eda`**, verified against remote. Remote sibling under `/workspace/archives/`; includes r4b qualification/staged physical/native trees, matching jobs, ECO/driver, frozen source snapshot, embedded/external file manifests. Control/retrieval evidence in same local directory; qualification/manifests/native compact/review in check1423. Prior raw outputs immutable.

MCP stopped ONLY **oz7bcyatxzj79y**; get_pod verified **EXITED** at **2026-11-13 14:42:43 UTC**, volume mount retained. Then disabled/read back **both** `scheduled-task:4b4ba139-7546-4ace-be1f-3c07ff7b39ea` and `scheduled-task:f20c5aa4-b473-4197-8122-273251f447a5`, nextRunAt null. Last-running uptime58093s at$0.56/h: calculated **$9.036689** current compute +$6.40prior=**$15.436689**, excludes transition seconds/storage, not invoiced; under$25.21:15 qualifier/21:32 stop controls were maintained until shutdown; scheduler required, not provider-enforced.

SDF omits SRAM/interconnect/timingchecks, samples pins8ns after edge; supplemental, not complete timing signoff. No full-v2 formal/hardware evidence. Next: offline review/use of r4b artifacts; separate authorization for new compute/submission. No push/merge/submit; unrelated compiler work preserved.

## Iterative metronome-v2-b (2026-11-13 01:26 UTC)

User directed continued fixes/reruns to timing+all-check closure on the same pod `oz7bcyatxzj79y`, no new resource. `tjy64mfk8b` retained. Existing10:32UTC cutoff and$0.56/h rate unchanged. Original `_final` finished failed00:49 (slow setup -0.196060ns); baseline archive downloaded and SHA256 verified, `data/raw/v2_full_20261112T2232/v2_completed_20261113T011943Z.tgz` (291285453bytes,729c72bc3c0f0fc3f6be299421c913f1bcc55b20b40cc06934e49eaf34cad76e). No stop was issued because newer user authorization requires another iteration.

Physical `metronome-v2-b` PID7609 resumes checkpoint44 with GRT setup repair margin6ns (was4); fixed60MHz target, RTL, SDC, tile/pins unchanged. Qualification PID7766 waits for physical then fresh postroute six timing/electrical checks, DRC/antenna/LVS, actual precheck, GL/SDF. `/workspace/results/metronome-v2-b{,_pnr}`, `/workspace/jobs/metronome-v2-b_{physical,qualification}.log`; native variant `/root/work/v2_full_20261112T2232_final_pnr/runs/metronome-v2-b`. Hash-identical software/RTL gates inherited explicitly. Driver and full handoff in STATUS.md. Both controllers updated/read back; next interval01:46:35UTC, hard stop10:32. Disable both only after verified EXITED. At the latest check get-pod reported RUNNING/10419s/$0.56/h: calculated$1.62 current compute plus$6.40 prior v2, not invoiced; storage additional. Planned12h$6.72, scheduler availability required, not provider-enforced cap.

## Active overnight full-v2 run (2026-11-12 22:50 UTC)

New pod **`oz7bcyatxzj79y`** (`jsc-v2-verify-20261112`), cpu5c16vCPU/32GB, EU-RO-1, image `ghcr.io/librelane/librelane:3.1.0.dev4`,40GB container disk, existing20GB network volume `tjy64mfk8b` at `/workspace`. Created22:32:04 UTC. Catalog read: HIGH stock EU-RO-1, $0.035/vCPU/h; get-pod read back RUNNING at **$0.56/h**. Jupyter reachable/authenticated at https://oz7bcyatxzj79y-8888.proxy.runpod.net. Same existing `~/.jsc/jupyter_token`; no credentials copied into repository. Existing stopped pods untouched.

Active tag **`v2_full_20261112T2232_final`**; results `/workspace/results/<tag>`, physical `/workspace/results/<tag>_pnr`, job `/workspace/jobs/<tag>_pipeline.log`; repo `/root/verify_v2_full_20261112T2232_final`; PID948. Setup complete TT9d13ff3e/PDK89d42ee6/LibreLane3.1.0.dev4. Source ce37924 and hashed new runners (archive0a6c7f3e). Initial/r2 attempts stopped before physical flow for runner preflight corrections; preserve all logs. Plan/control/retrieval: [V2_OVERNIGHT_20261112.md](V2_OVERNIGHT_20261112.md).

Completion checks every30min (first23:10:48 UTC), task `scheduled-task:4b4ba139-7546-4ace-be1f-3c07ff7b39ea`; hard stop13Nov10:32UTC, task `scheduled-task:f20c5aa4-b473-4197-8122-273251f447a5`. Pipeline times out after11h; external T3 controller stops compute. **This depends on scheduler availability, not a provider-enforced spend cap.** Planned maximum12h = **$6.72 compute**, calculated from live price; existing volume storage additional. Previous v2 estimate $6.40/$25, so combined planned compute <=$13.12. Stop this newly created pod after archival; keep volume. No v2 physical pass claimed yet.

Created 2026-11-11 under user authorization U2 (DECISIONS.md). Account access: Runpod MCP server `runpod`; load the `runpod:runpod-mcp` skill before the first Runpod tool call.

## Resources (created by this project)

| Resource | Id | Details | Billing (from reads) |
|---|---|---|---|
| Network volume | `tjy64mfk8b` (`jsc-asic`) | 20 GB STANDARD, EU-RO-1, mounted at `/workspace` | per GB from creation until deleted, pod or not |
| Pod | `omk3wb0c5g5ee6` (`jsc-flow`) | cpu3g 8 vCPU / 32 GB, EU-RO-1, 40 GB container disk, image `ghcr.io/librelane/librelane:3.1.0.dev4`, port `8888/http`, env `JSC_TOKEN` | $0.32/h while running (list-cpu-types read: cpu3g $0.04/vCPU/h). Created 2026-11-11 00:24 UTC |

The ns-accel project's pods and volume `uecxg1p0md` are **not ours**; never touch them.

## Access (HTTPS only)

The laptop cannot reach `ssh.runpod.io:22` (checked 2026-11-11). The pod runs a token-protected Jupyter Server on 8888 behind `https://<pod>-8888.proxy.runpod.net`. Client `code/flow/runpod/podctl.py` (`run`, `bg`, `put`, `get`, `pack`, `ping`); token in `~/.jsc/jupyter_token` (outside the repo). From Git Bash: `export JSC_POD=<pod> MSYS_NO_PATHCONV=1` and use repo-relative local paths. `put` converts CRLF to LF for text files. `bg` starts a new session so jobs survive the terminal closing (plain `nohup` jobs were killed).

Pod start command (`/bin/sh -c`; the image's zsh path in exec form crash-looped): sets `LD_LIBRARY_PATH` to the Nix-store libstdc++, creates `/root/jv` (venv with jupyter_server, terminado) on container disk, then runs Jupyter rooted at `/workspace`. Boot to ready about 1 min after the image is cached (1.6 GB compressed pull about 1 min).

Image facts: Nix-based; tools on PATH: OpenROAD 2026-02-17, Yosys 0.69, Magic 8.3.677, KLayout 0.30.12, Netgen 1.5.323, Icarus 13.0, Verilator 5.046, ciel 3.2.0, LibreLane 3.1.0.dev4, git, bash. No `make`, `ps`, `free`. pip wheels need Nix-store libraries: `code/flow/runpod/podenv.sh` sets `LD_LIBRARY_PATH` (libstdc++, libcairo, ...).

## Layout

- `/root/tt` tt-support-tools (pinned), `/root/ttvenv` Python with LibreLane visible plus TT deps, `/root/pdk` ciel PDK: all container disk, rebuilt by `setup_flow.sh` (about 1 min).
- `/root/work/<tag>/` flow work directories (container disk, lost on stop).
- `/workspace/jsc/flow/` uploaded scripts; `/workspace/jsc/upload/` uploaded project tarballs.
- `/workspace/results/<tag>/` per-run results (harden.log, stats, cells, warnings, run_text.tgz, final/, tt_submission/, versions.txt); `/workspace/results/runs.log` one line per run.
- `/workspace/jobs/*.log` background job logs.

## Running

1. `podctl put code/flow/runpod/{setup_flow.sh,tt_harden.sh,podenv.sh} jsc/flow/...`
2. `podctl bg "bash /workspace/jsc/flow/setup_flow.sh" /workspace/jobs/setup.log` (once per pod)
3. Pack the TT project (info.yaml, src, test, docs at the tarball root), `put` it to `jsc/upload/`, then `podctl bg "bash /workspace/jsc/flow/tt_harden.sh /workspace/jsc/upload/X.tgz TAG" /workspace/jobs/TAG.log`. Tags are never reused.

## Spend log

| Date (UTC) | Event | Running total (estimate from list prices) |
|---|---|---|
| 2026-11-11 00:24 | pod created, volume created | starts |
| 2026-11-11 13:35 | r2 variants archived/stopped after failed GRT; D17 mapped gate-level checks passed and new route running | about $4.22 compute, calculated at recorded $0.32/h assuming uninterrupted billing since00:24; storage excluded, not an account-billing read; within U2 $25 cap |

## 2026-11-11 ~18:35 UTC: pod terminated (v1.0 saved)

- **Pod.** `omk3wb0c5g5ee6` (jsc-flow, cpu3g 8 vCPU / 32 GB, EU-RO-1) terminated at the user's request after the v1.0 commit (`76cb751`, tag `metronome-v1.0`). It was confirmed gone with get-pod (404).
- **Spend.** The final get-pod read showed $0.32/h and uptime 66,711 s (18.5 h), so the pod cost about **$5.93**. This is calculated from list price times uptime, not taken from an invoice.
- **Volume.** `tjy64mfk8b` (20 GB) is kept and still bills storage. It holds `/workspace/results` (every run, the v1.0 bundle, precheck and GL logs, the checkpoint archive) and `/workspace/jsc/flow` (scripts).
- **Lost with the pod.** The container disk: `/root/work` placement/route checkpoints and the tool installs. `setup_flow.sh` rebuilds the tools in about 1 min on a new pod.

## 2026-11-12 ~11:42 UTC: v2 pod stopped (U10 gate met)

- **Pod.** `95t05xzcwd33an` (`jsc-flow-v2`, cpu5c 16 vCPU / 32 GB, EU-RO-1, $0.56/h from get-pod) was created 2026-11-12 00:35 UTC for the v2 skeleton iterations and stopped after r4 passed (pod-action stop; get-pod read back `status: EXITED`, actions start/terminate). Container disk (`/root/work`, tools) is lost on stop; `setup_flow.sh` rebuilds tools in about 1 min.
- **Spend.** The last running get-pod read showed uptime 39,955 s (11.1 h), so about **$6.22** compute (list price times uptime, not an invoice). About 7 h of that was idle: 03:17-08:13 after r1 (watcher had timed out) and 09:33-11:37 after r4 (bash watcher died on Windows fork errors). The polling script is now pure Python (`wait_pod.py` in the session scratchpad; port it to `code/flow/runpod/` if reused). v2 cap $25 (U4): about $6.22 used.
- **Volume.** `tjy64mfk8b` kept; `/workspace/results/v2pnr_r*` hold the full views (final/, tt_submission/ with GDS).
- **2026-11-12 11:56-12:16 UTC.** Pod `95t05xzcwd33an` restarted for the back-annotated GL runs, then stopped (EXITED, read back). get-pod uptime 1,187 s at $0.56/h: about **$0.18**. v2 compute total about **$6.40** of the $25 cap.
