---
name: architecture-judge-role
description: "How the user wants architecture discussions run on the Jane Street ASIC entry — propose and judge, don't interview"
metadata:
  node_type: memory
  type: feedback
  originSessionId: a465f771-b60b-4188-994b-ac87f8df185c
  modified: 2026-11-10T23:42:04.968Z
---

On the Jane Street ASIC entry ([[jane-street-asic-competition-brief]]) the user wants me to act as an architecture judge: say plainly which ideas are good or bad, give my own take, and favour architectures that are "properly interesting, modular".

When asked to brainstorm or redo ideas, present reworked ideas with verdicts directly. On 2026-11-10 the user twice declined a round of clarifying questions ("no just redo the ideas and present them to me").

**Why:** they use the thread to bounce ideas and want judgement and concrete proposals, then hand the written architecture off to others.

**How to apply:** lead with a recommendation and verdicts, keep questions to ones that would change the ranking, and write hand-off documents so they stand alone. My interpretation: this is about architecture discussion on this project, not a general ban on questions.

Standing preferences stated in the same thread (2026-11-10): primary demo target is 10 Mbit Ethernet with low-speed USB as a stretch; no stream-pipeline architecture; the user likes fabric (eFPGA-style) ideas.
