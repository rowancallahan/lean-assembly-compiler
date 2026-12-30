# FUTURE: a Lean function on an FPGA

An idea of the owner for later. Nothing is built, and nothing here is measured. Two ways; the second is the more interesting one.

## Way 1: nano's RISC-V code on a proved processor
1. A small RISC-V processor as a Lean function `step : State → State` on bits, proved against the Sail model that nano's RISC-V theorem uses. Only RV64I and what nano emits: no interrupts, no privilege levels.
2. A netlist as a small Lean type (gates or lookup tables, and flip-flops) whose meaning takes a few lines.
3. A translator from 1 to 2, proved once or checked per result. No Verilog in the trusted part.

Together one theorem: Lean program → nano → RISC-V bytes → processor → netlist.

## Way 2: a Lean function straight to a circuit
No processor. nano's front end could be shared; only the back end is new. The theorem is the same at each step: the circuit gives the value of the function.
* **A. Functions of fixed size** (`UInt64` arithmetic, `if`, `match` on numbers, structures, no loop): gates that answer in one clock cycle.
* **B. Loops** `| 0 .. | n + 1 ..` whose arguments are words: registers, one round per clock cycle.
* **C. Lists:** memory blocks on the chip with a fixed largest length, or a stream of one byte per clock cycle.

## What stays trusted
The FPGA maker's place-and-route and bitstream, clock and timing, and memory outside the chip.

## Look at before starting (names from the coordinator, not read by us yet)
* *Processors:* QiMeng-TheoremV (arXiv 2611.36857: PicoRV32 and a repaired out-of-order core in Lean 4 against Sail; no code found on 2026-12-30); Proof chip (github.com/Vivek0712/proof-chip, Apache-2.0: an RV32I core, solver checks
  with riscv-formal, netlist compared with the core); Kami and bedrock2; VAMP.
* *To hardware:* Lutsig (verified Verilog to netlist, HOL4); Clash (Haskell to hardware); Sparkle (a hardware language in Lean 4, cited in the paper above); Kôika.

## Known obstacles
* nano emits RV64; the two RISC-V cores in Lean above are RV32.
* `bv_decide`, the natural tool for facts about gates, brings an axiom of its own; our theorems allow only `propext`, `Classical.choice` and `Quot.sound`.
