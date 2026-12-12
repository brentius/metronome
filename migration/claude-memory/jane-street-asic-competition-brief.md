---
name: jane-street-asic-competition-brief
description: "Source URL, deadline and hard constraints for the Jane Street protocol emulator ASIC competition this project targets"
metadata:
  node_type: memory
  type: reference
  originSessionId: a465f771-b60b-4188-994b-ac87f8df185c
  modified: 2026-11-10T20:59:38.112Z
---

The project is an entry for Jane Street's protocol emulator ASIC competition.

- Brief: https://blog.janestreet.com/protocol-emulator-asic-competition/ (read 2026-11-10; the post was last updated 2026-11-09 and has an FAQ that may change, so re-read it before relying on details)
- Submission deadline: 2027-01-18. Winners announced early February 2027, tapeout on the March 2027 Tiny Tapeout CMOS5L shuttle. About four designs get taped out.
- Hard constraints: IHP 130nm CMOS5L via Tiny Tapeout, 8x4 tiles (about 32K logic cells, about 1 mm²), 24 digital pins (8 in, 8 out, 8 bidirectional) plus clock and reset, clock from the demo board's RP2350 with 60 MHz confirmed OK, about 10 ns pad round trip, SRAM macros allowed, program loading is part of the design.
- Start from https://github.com/TinyTapeout/ttihp-verilog-template (main branch).
- Judging: no fixed weights. Flexibility (reprogrammable for protocols it was not designed for) is the main criterion; novelty, verification approach and write-up quality are weighted heavily. Fixed UART/SPI/I2C blocks on one die are explicitly rejected.
- Required deliverables: RTL, tests, passing GDS/precheck, architecture and instruction set docs, assembler or toolchain with example programs, verification write-up.
- Contact for questions: asic-competition@janestreet.com

The user uses me as an architecture judge and sounding board for this entry: see [[architecture-judge-role]].
