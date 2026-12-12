---
name: local-oss-cad-suite
description: "Yosys, Icarus, cocotb, sby are installed locally in OSS CAD Suite at %USERPROFILE%\\tools\\oss-cad-suite (not on PATH)"
metadata:
  node_type: memory
  type: reference
  originSessionId: 1b5526af-37d2-46aa-af10-1397730433e3
  modified: 2026-11-15T22:14:58.345Z
---

OSS CAD Suite lives at `%USERPROFILE%\tools\oss-cad-suite` (scripts default there since 2026-12-11; override with `OSS_CAD_SUITE`) (Yosys 0.70+190, Icarus 14 devel, cocotb, sby). It is NOT on PATH: in PowerShell, dot-source `code\tools\env.ps1` (or the suite's `environment.ps1`) first (yosys.exe fails with exit 255 without it). Don't claim "no local simulator" or install yowasp; the user corrected this on 2026-11-15. Physical flow (OpenROAD/LibreLane) is not local: use the TT GitHub Action or the RunPod pod ([[runpod-flow]]).
