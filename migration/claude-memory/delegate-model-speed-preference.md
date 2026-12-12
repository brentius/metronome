---
name: delegate-model-speed-preference
description: User overrode AGENTS.md DeepSeek default for speed; long delegate tasks went to Claude Sonnet / GPT Sol
metadata:
  node_type: memory
  type: feedback
  originSessionId: 479b1840-ea49-40c4-8f7e-6d9ebb4a3e39
  modified: 2026-11-19T14:30:58.951Z
---

On 2026-11-19 the user found DeepSeek V4.1 Flash delegates too slow (about 2 h on the hardware-verification items) and switched the work to Claude Sonnet 5.5 (medium) and GPT-6.2 Sol (medium, Codex). They briefly reverted to DeepSeek, then switched back. AGENTS.md still names DeepSeek as the default.

**Why:** wall-clock speed mattered more than token cost for multi-hour sim/test tasks.

**How to apply:** for long, substantive delegate work, mention the speed tradeoff, or ask which model to use, rather than defaulting silently to DeepSeek. Keep DeepSeek for small or cheap tasks unless told otherwise.
