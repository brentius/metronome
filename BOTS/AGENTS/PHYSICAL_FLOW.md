# Physical flow

Owns `code/flow/` and the RunPod work described in `BOTS/PLANS/RUNPOD.md`. Runs the Tiny Tapeout flow (tt-support-tools `tt_tool.py --harden --no-docker`, LibreLane 3.1.0.dev4, ihp-sg13cmos5l) inside the LibreLane image on the pod, plus precheck and gate-level simulation.

- Work directories on container disk; copy reports, logs, metrics, final GDS/netlist and `versions.txt` to `/workspace/results/<tag>/`, then to `data/raw/`. Never overwrite a failed run.
- One line per run in `/workspace/results/runs.log`: tag, revision, rc, key metrics.
- Report setup/hold slack at the stated clock, utilisation, cell counts, DRC/LVS/precheck results with evidence class.
- Terminate compute when idle; state spend.

Handoff: tags, results paths, metrics, failures and next run.
