# CLEAN_STOP: what a stopped run does

Branch `keep_round1_cleanstop`, from `keep_round1_ownerdecisions` @ 377f0f76. Lean 4.35.0-rc3.

## 1. Sizing (first step)
Two stops exist: the buffer capacity (2^21 words, status -2) and too little work memory (status -1).

| piece | -1 (work memory) | -2 (capacity) |
|---|---|---|
| Generated code reaches the stop's stub (`Templates.gen_mainN`, `MainRuns`) | proved | proved |
| Stub returns to the caller, on any target | proved: `JT.host_room`, `JT.host_tiny` | **missing** (same stub shape, words 6-10) |
| Output length register is 0 | true in the code, **not stated** | **missing** |
| Compiler statement per target | `CompileRuns`: only if the source computes an output and it fits | **missing** |
| Headline (`emitXs` level) | **missing** | **missing** |

All machine-level lemmas are generic in the target, so one proof serves Sail RISC-V, DeepMind ARM and Kraken x86-64.
Size: small. No new simulation work.
