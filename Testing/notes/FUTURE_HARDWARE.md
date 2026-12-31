# FUTURE: a Lean function on an FPGA

An idea of the owner for later. Nothing is built, and nothing here is measured. Two ways; the second is the more interesting one.

## The goal, in the owner's words (2026-12-31)
"I want to be able to compile a function to a netlist that an FPGA can run in verilog, and that we confirm equals the encoded output of our lean function the same way. This is very long term."
So: the promise has the form of `nano_theorem`: input bytes in, the encoded output of the Lean function out, for every input, with the circuit in the place of the machine.
First idea to try: write the Verilog out and let an existing tool read it back into Lean (TheoremV, below), so that our printer need not be trusted.

Decided by the owner on 2026-12-31: last of all, after the operating system; it need not be fast; borrow what others have proved (with credit, licence permitting). Two safe stops on the way: RISC-V code, and Verilog.
Order: Lean function -> RISC-V bytes (nano, proved) -> slow RISC-V core in Verilog (proved against Sail) -> gates (checked) -> FPGA. Small functions of fixed size may go straight to gates: `Testing/gates` is a first try.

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

* *TheoremV, read on 2026-12-31 (arXiv 2611.36857v3):* it CHECKS Verilog, it does not make any. Yosys (open source) reads the Verilog, their compiler turns that into a Lean state machine, and language models write
  the proof that it equals a reference (Sail, C). PicoRV32 against Sail: 13 hours, 77,580 lines of proof. Trusted: Yosys, their compiler (tested, not proved), Lean's axioms and "native LRAT certificate checking" (more than our three axioms).
  Still no public code found. PicoRV32 is RV32I, proved with FENCE rd = 0; the out-of-order core has 31 instructions, no byte loads.
  Use for us: Way 2 = our circuit as Verilog, read back by such a compiler, equal to the circuit in Lean. Way 1 = a proved core, if it becomes public and has 64 bits.

* *Sparkle (github.com/Verilean/sparkle, Apache-2.0, Lean 4.35/4.36, very active; README and docs/VED.md read on 2026-12-31): NEAREST TO WAY 2.* A circuit is a Lean function over `Signal`s and becomes SystemVerilog; for the
  shapes it supports there is a kernel-checked theorem that its intermediate form computes what the Lean declaration computes. Try it before building anything of our own: nano's part could be only the step from an ordinary
  Lean function on bytes to a Sparkle circuit.
* *SaltWorks (github.com/jyh/saltworks):* Lean, down to a chip that was made; its own correction of 2026-10-05: the core was not proved before production, and 3 of 31 instructions were wrong.

* *Proof chip, README read on 2026-12-31 (github.com/Vivek0712/proof-chip, Apache-2.0): NEAREST TO WAY 1.* RV32I core in Verilog; 44 of 44 riscv-formal checks; netlist equal to the core; runs on a Tang Nano 4K board; for 81 of 82
  small programs a solver proof from the source expression to the gates. By solvers, not in Lean, and one proof for each program, not for all.
* *From the FPGA file back to gates:* Project IceStorm (Lattice iCE40) and Yosys (ISC licence). SaltWorks is Apache-2.0.

## Known obstacles
* nano emits RV64; the two RISC-V cores in Lean above are RV32.
* `bv_decide`, the natural tool for facts about gates, brings an axiom of its own; our theorems allow only `propext`, `Classical.choice` and `Quot.sound`.
