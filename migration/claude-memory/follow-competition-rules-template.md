---
name: follow-competition-rules-template
description: "On the Jane Street ASIC entry, re-read the blog rules first and build inside the TT ttihp-verilog-template; don't improvise structure or flow"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 88bb0b1d-f660-439a-b3e2-59c801e28a5c
  modified: 2026-11-11T20:39:50.949Z
---

On 2026-11-11 the user corrected me when I launched v2.0 work: "as instructed in the jane street blog, start with the tiny tapeout verilog template ... don't go off doing your own thing - read the rules!"

**Why:** v1.0 never used the template as its repo (it generated a template-shaped project at harden time and hardened locally). The rules require starting from TinyTapeout/ttihp-verilog-template (main branch, CMOS5L) with the TT GitHub Action flow by default; local hardening only if the action exceeds 6 h.

**How to apply:** before planning any phase of [[jane-street-asic-competition-brief]] work, re-read https://blog.janestreet.com/protocol-emulator-asic-competition/ and check the plan against it. Keep the submission view in the template layout (info.yaml, src/, test/, docs/info.md, .github/workflows/). Present a rules-checked plan before launching parallel agents. See also [[architecture-judge-role]].
