# What changes in Spec: the whole difference

Compared with `7c6dc6945` (keep_round1_lists): `Spec/`, `Testing/x86/Spec/`, the headline files in `Main/`, `headline_statements.txt`, and `Nano/Expr/EntrySrc.lean` (the word `Finishes` of the headline). Nothing else in them changes
(this file is made from `git diff`, and every changed line stands here once; only the check sums in `Spec/FROZEN.sha256` are left out).

"Can be met" names a proved theorem that such a case exists. "Planted" names a proved theorem that a wrong version is refused.

## 1. The return address: the caller's code may be there (A5)

The run ends when it arrives at the return address **for the first time**. Until now the rule was that no memory is there, which is never so on a real computer.

```diff
# Spec/Top.lean
-/-- The machine takes no step from this state: it stopped (or faulted). -/
-def Halted (machine : Machine) (state : machine.State) : Prop := machine.step state = none
+/-- the machine runs until its program counter is `address` for the first time -/
+inductive RunsTo (machine : Machine) (address : UInt64) : machine.State → machine.State → Prop
+  | stop {state} : (machine.observe state).programCounter = address → RunsTo machine address state state
+  | step {state next finish} : (machine.observe state).programCounter ≠ address → machine.step state = some next →
+      RunsTo machine address next finish → RunsTo machine address state finish
```

A new word: the machine runs until its program counter is at an address for the first time. `Halted` ("no next step") is not needed any more.

```diff
# Spec/Top.lean
-  /-- the return address is in RAM, and no byte is loaded there: the machine cannot fetch an instruction at it -/
+  /-- the return address is in RAM -/
-  returnAbsent : (machine.observe state).memory call.returnAddress = none
+  /-- the caller goes on at the return address: its byte lies outside the call's blocks; memory may exist there -/
+  returnOutside : ∀ block ∈ call.blocks (machine.observe state).programCounter code.length, Outside call.returnAddress block
```

The start condition now asks only that the return address lies in none of the call's blocks. (The first pair of lines is comment only.)

```diff
# Spec/Alloc.lean
-    ∃ finishState, Runs machine startState finishState ∧
-      (machine.observe finishState).programCounter = call.returnAddress ∧
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
-      KeptRegisters machine startState finishState ∧ machine.configured finishState ∧
-      Halted machine finishState
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
-    ∃ finishState, Runs machine startState finishState ∧
-      (machine.observe finishState).programCounter = call.returnAddress ∧
-      (machine.observe finishState).register machine.mapping.status ≠ oomFlag ∧
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
+      (machine.observe finishState).register machine.mapping.status = 0 ∧
-      KeptRegisters machine startState finishState ∧ machine.configured finishState ∧
-      Halted machine finishState
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

```diff
# Spec/Loader.lean
-    ∃ finishState, Runs machine startState finishState ∧
-      (machine.observe finishState).programCounter = call.returnAddress ∧
-      (machine.observe finishState).register machine.mapping.status ≠ oomFlag ∧
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
+      (machine.observe finishState).register machine.mapping.status = 0 ∧
-      KeptRegisters machine startState finishState ∧ machine.configured finishState ∧
-      Halted machine finishState
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
-    ∃ finishState, Runs machine startState finishState ∧
-      (machine.observe finishState).programCounter = call.returnAddress ∧
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
-      KeptRegisters machine startState finishState ∧ machine.configured finishState ∧
-      Halted machine finishState
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

In the four statements, the one word `RunsTo` stands for the first two of the three old lines, and makes the second stricter: it ran, and it is at the return address **for the first time**. The third, "it cannot go on", is gone without replacement. (The lines with `status` are section 5.)

```diff
# Spec/Alloc.lean
-`oomFlag` exactly when the run is out of memory. -/
+`oomFlag` exactly when the run is out of memory. (Weaker than `RunsTo`: some run ends there, not that it is the first time.) -/
-/-- Correct (what comes out): with enough memory the code returns with the right output and no flag. -/
+/-- Correct (what comes out): with enough memory the code returns with the right output and no flag. (`Runs`: as above.) -/
-(5) the finish state is Halted -/
+(5) the run ends when it arrives at the return address for the first time -/
-the output block and the work block may change, (5) the finish state is Halted -/
+the output block and the work block may change, (5) the run ends when it arrives at the return address for the first time,
+(6) the right output is reported as success: 0, also for an empty output -/
```

Comment only. The two `Weak` statements keep their old wording: they are weaker on purpose and follow from the others.

* Can be met: `riscv_return_nop`, `arm_return_nop`, `x86_return_nop` (a start with an instruction of the caller at the return address); `copy_runs` (a whole run on x86-64 from such a start).
* Planted: `second_visit_out` (a run that passes the return address and comes back later: the old words accept its end, `RunsTo` does not).

## 2. The alignment of the return address (F1)

Each machine states which return addresses its callers can have: every address on x86-64, multiples of 2 on RISC-V (its instructions may be two bytes long; the model has them switched on), multiples of 4 on ARM (as until now). The owner, 2027-01-01, on RISC-V: "yes multiple of 2".

```diff
# Spec/Top.lean
+  /-- a return address must be a multiple of this: the least the machine's instruction fetch asks for -/
+  returnAlignment : Nat
-  returnAligned : call.returnAddress.toNat % 4 = 0
+  returnAligned : call.returnAddress.toNat % machine.returnAlignment = 0
```

```diff
# Testing/x86/Spec/X86/Kraken.lean
+  returnAlignment := 1
```

```diff
# Spec/ARM/DeepMind.lean
+  returnAlignment := 4
```

```diff
# Spec/ARM/Sail.lean
+  returnAlignment := 4
```

```diff
# Spec/RiscvMachine.lean
+  returnAlignment := 2
```

* Can be met: `x86_start_odd` (a correct start on x86-64 that returns to an odd address); `riscv_return_two` (one on RISC-V whose return address is 2 mod 4, with two-byte instructions there); `compileC_returns_two` (the whole run of the copy program from such a start, on every input).
* Planted: `riscv_odd_refused` (on RISC-V an odd return address is still no correct start).
* No conclusion changes. On x86-64 and RISC-V the theorems now cover more callers.

## 3. Too little work memory, or an output that does not fit its block

The owner, 2027-01-01: "yes those errors are allowed", separate error types, with standard numbers. Until now Spec promised nothing for an output that is too long, and for too little work memory only the number. Now: the code returns, says which of the two it is, and leaves the output block and all other memory outside the work block alone.

```diff
# Spec/Alloc.lean
-/-- The reported out-of-memory value. -/
-def oomFlag : UInt64 := 0xFFFFFFFFFFFFFFFF
+/-- The reported value for too little work memory: -12, POSIX `ENOMEM` negated, as a kernel returns it (12 on Linux, FreeBSD and macOS). -/
+def oomFlag : UInt64 := 0xFFFFFFFFFFFFFFF4
```

```diff
# Spec/Alloc.lean
+/-- The reported value for an output that is longer than its block: -34, POSIX `ERANGE` negated (34 on Linux, FreeBSD and macOS). -/
+def outputFlag : UInt64 := 0xFFFFFFFFFFFFFFDE
```

Too little work memory is reported as -12 (it was -1), an output longer than its block as -34. These are POSIX's `ENOMEM` and `ERANGE`, negated as a kernel returns them; 12 and 34 are the same on Linux, FreeBSD and macOS.

```diff
# Spec/Alloc.lean
+/-- The work memory is too small or the output does not fit its block: the code returns, reports which (out of memory first)
+and length 0, and changes no memory outside the work block. -/
+def CompileReports {P : Type} [Program P] (machine : Machine) (compile : P → Option CompiledA) : Prop :=
+  ∀ {α β : Type} (program : P) (compiled : CompiledA) (f : α → β) (encodeInput : α → List UInt8)
+    (encodeOutput : β → List UInt8) (argument : α) (startState : machine.State) (call : Call),
+    compile program = some compiled →
+    Computes program f encodeInput encodeOutput →
+    StartCorrect machine startState call compiled.code (encodeInput argument) →
+    (call.workLength < memoryNeeded compiled (encodeInput argument) ∨ call.outputLength < (encodeOutput (f argument)).length) →
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
+      (machine.observe finishState).register machine.mapping.status =
+        (if call.workLength < memoryNeeded compiled (encodeInput argument) then oomFlag else outputFlag) ∧
+      (machine.observe finishState).register machine.mapping.outputLength = 0 ∧
+      (∀ address, Outside address (call.workAddress, call.workLength) →
+        (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

If the work memory is too small, or the output is longer than its block, the code returns to the caller with -12 or -34 (-12 if both are true), reports length 0, and has changed no memory outside the work block.

```diff
# Spec/Loader.lean
+/-- `CompileReports` for start states that also meet `LoaderMaps X W`. -/
+def CompileReportsLoaded {P : Type} [Program P] (machine : Machine) (X W : machine.State → Nat → Prop)
+    (compile : P → Option CompiledA) : Prop :=
+  ∀ {α β : Type} (program : P) (compiled : CompiledA) (f : α → β) (encodeInput : α → List UInt8)
+    (encodeOutput : β → List UInt8) (argument : α) (startState : machine.State) (call : Call),
+    compile program = some compiled →
+    Computes program f encodeInput encodeOutput →
+    StartCorrect machine startState call compiled.code (encodeInput argument) →
+    LoaderMaps X W startState call compiled.code →
+    (call.workLength < memoryNeeded compiled (encodeInput argument) ∨ call.outputLength < (encodeOutput (f argument)).length) →
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
+      (machine.observe finishState).register machine.mapping.status =
+        (if call.workLength < memoryNeeded compiled (encodeInput argument) then oomFlag else outputFlag) ∧
+      (machine.observe finishState).register machine.mapping.outputLength = 0 ∧
+      (∀ address, Outside address (call.workAddress, call.workLength) →
+        (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

The same for machines that also ask for page permissions (ARM, x86-64).

* Can be met, output too long: `compileC_long`, `compileNano_long`, `compileNanoX86_long` (the copy program, any input that is not empty, an output block of no bytes: the start exists and the run ends with -34).
* Can be met, work memory too small: `compileC_small`, `compileNano_small`, `compileNanoX86_small` (the copy program, every input, an output block that fits exactly, no work memory: the start exists and the run ends with -12).
* Planted: `..._other_refused` and `..._small_other_refused` for each compiler: the same statement with 0 ("all is well"), with the other of the two numbers, or with the OLD number (-3, -1) is false.
* Outside Spec, for completeness: the stop at a full list, which no run on the three machines can reach, is -105 (Linux's `ENOBUFS`; it was -2).
* Not covered: that the computer cannot give a work block at all. Compiled code only knows the block it is given; that error belongs to the program that calls it.

## 4. Four programs that a compiler has to serve (A1)

Without this, a compiler that refuses every program, or says that each needs more memory than the machine has, would count as correct.

```diff
# Spec/Alloc.lean
+/-- a program that a compiler has to serve: its text, and what it means in plain Lean -/
+structure NamedProgram where
+  text : String
+  meaning : List UInt8 → List UInt8
```

```diff
# Spec/Alloc.lean
+/-- the input, unchanged -/
+def copyProgram : NamedProgram where
+  text := "def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
+  | 0, x, i, o => o
+  | n + 1, x, i, o => f n x (i + 1) (put o (rd x i))
+def m (x : List UInt8) : List UInt8 := f (len' x) x 0 []"
+  meaning input := input
```

```diff
# Spec/Alloc.lean
+/-- ASCII lower-case letters made upper case -/
+def upperProgram : NamedProgram where
+  text := "def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
+  | 0, x, i, o => o
+  | n + 1, x, i, o => f n x (i + 1) (put o (if 96 < rd x i then if rd x i < 123 then rd x i - 32 else rd x i else rd x i))
+def m (x : List UInt8) : List UInt8 := f (len' x) x 0 []"
+  meaning input := input.map fun b => if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
```

```diff
# Spec/Alloc.lean
+/-- one byte: the sum of the input bytes, modulo 256 -/
+def sumProgram : NamedProgram where
+  text := "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
+  | 0, x, i, a => a
+  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)
+def m (x : List UInt8) : List UInt8 := put [] (f (len' x) x 0 0)"
+  meaning input := [input.foldl (· + ·) 0]
```

```diff
# Spec/Alloc.lean
+/-- one byte: the first input byte (0 if there is none) plus 6, modulo 256 -/
+def firstPlusSixProgram : NamedProgram where
+  text := "def a (p q : UInt64) : UInt64 := p + q * 3
+def m (x : List UInt8) : List UInt8 := put [] (a (rd x 0) 2)"
+  meaning input := [input.headD 0 + 6]
```

```diff
# Spec/Alloc.lean
+def named : List NamedProgram := [copyProgram, upperProgram, sumProgram, firstPlusSixProgram]
```

Four small programs, each with what it means in plain Lean.

```diff
# Spec/Alloc.lean
+/-- work memory that must be enough for a named program: 64 KiB and 64 bytes for each input byte -/
+def memoryRoom (inputLength : Nat) : Nat := 65536 + 64 * inputLength
```

The work memory that must be enough: 64 KiB and 64 bytes for each input byte.

```diff
# Spec/Alloc.lean
+/-- every named program means what it says, is compiled, and runs within `memoryRoom`. It speaks of the listed programs only, and not
+of what the code does: it stands beside `CompileCorrect`, never alone. -/
+def CompileServes {P : Type} [Program P] (compile : P → Option CompiledA) (ofText : List UInt8 → P) : Prop :=
+  ∀ p ∈ named,
+    (∀ input, input.length ≤ maxInput → Program.run (ofText p.text.toUTF8.toList) input = some (p.meaning input)) ∧
+    ∃ compiled, compile (ofText p.text.toUTF8.toList) = some compiled ∧
+      ∀ input, input.length ≤ maxInput → memoryNeeded compiled input ≤ memoryRoom input.length
```

Each of the four means what is written beside it, is accepted, and needs no more than that.

One pinned statement more, beside the headline of each machine (RISC-V shown; ARM and x86-64 have `CompileCorrectLoaded` in front). `nano_theorem` itself keeps its words.

```lean
theorem compileC_correct_serves : (CompileCorrect riscv compileC) ∧ (CompileServes compileC SrcC.mk)
```

```diff
# Testing/scripts/headline_statements.txt
+## MemBound.compileC_correct_serves 2506504080
+Proven.Top.Alloc.CompileCorrect Proven.Top.riscv NanoMain.compileC ∧ Proven.Top.Alloc.CompileServes NanoMain.compileC NanoMain.SrcC.mk
+
+## MemBound.compileNanoX86_correct_serves 402304939
+Proven.Top.Alloc.CompileCorrectLoaded Proven.Top.x86K Proven.Top.X86Executable Proven.Top.X86Writable X86K.compileNanoX86 ∧
+  Proven.Top.Alloc.CompileServes X86K.compileNanoX86 NanoMain.SrcC.mk
+
+## MemBound.compileNano_correct_serves 81272534
+Proven.Top.Alloc.CompileCorrectLoaded Proven.Top.armDM Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable NanoMain.compileNano ∧
+  Proven.Top.Alloc.CompileServes NanoMain.compileNano NanoMain.SrcC.mk
+
```

The statements above (one for each machine) as Lean prints them, compared by every gate. They protect only the listed programs (WEIRD.md F2 to F4).

* It protects **only the listed programs**. Every other program may still be refused, or be said to need too much memory. A compiler that knows these four and nothing else would pass.
* It says nothing about what the code does. So it always stands beside `CompileCorrect`: `compileC_correct_serves`, `compileNano_correct_serves`, `compileNanoX86_correct_serves` state both together.
* Can be met: those three theorems; `compileC_ends`, `compileNano_ends`, `compileNanoX86_ends` (each program really runs in that memory and ends with its answer).
* Planted: `refuses_all_out`, `any_code_out` (the two empty compilers above), `..._wrong_refused` (a wrong meaning beside a text), `planted_copy` (a tenth of the memory per byte is not enough).

## 5. A right answer reports success: status 0

The owner, 2027-01-01: "yes a right answer must report success if it is able to do it with no issues". Until now a right answer could come with any number except the one for out of memory: with -34, say, or with the 1 that the compiler gave for an empty output. Now the status of a right answer is 0, also when the output is empty.

**Status 0 alone does not say that a program was compiled.** The theorems speak only of programs that the compiler accepts. A compiler that refuses a program ends with status 0 and length 0, so its caller must look at the length too (or at exit code 4 of the test runner).

The lines stand in section 1, in `CompileCorrect` and `CompileCorrectLoaded`: `status ≠ oomFlag` became `status = 0`, with the comment (6). The two `Weak` statements keep the old words and follow from the new ones.

```diff
# Nano/Expr/EntrySrc.lean
-returns, without the out-of-memory flag, `v` in the output block and its length in the length register, every other
-byte outside the output prefix and the work block unchanged, the kept registers kept, the machine configured, and halted (no step at the finish).
+returns, reports success (status 0), `v` in the output block and its length in the length register, every other
+byte outside the output prefix and the work block unchanged, the kept registers kept, the machine configured, for the first time.
-  Runs machine startState finishState ∧
-    (machine.observe finishState).programCounter = call.returnAddress ∧
-    (machine.observe finishState).register machine.mapping.status ≠ oomFlag ∧
+  RunsTo machine call.returnAddress startState finishState ∧
+    (machine.observe finishState).register machine.mapping.status = 0 ∧
-    KeptRegisters machine startState finishState ∧ machine.configured finishState ∧ Halted machine finishState
+    KeptRegisters machine startState finishState ∧ machine.configured finishState
```

`Finishes` is the word the headline uses for "the run ends with this output". **The headline's text does not change, but its meaning does, one level down**: the same two changes, `RunsTo` and status 0.

* Can be met: `compileC_ends`, `compileNano_ends`, `compileNanoX86_ends` (section 4) say `status = 0`.
* Planted: `compileC_right_must_say_0`, `compileNano_right_must_say_0`, `compileNanoX86_right_must_say_0`: "the right output with -34", "with -12" and "with 1" are false.
* Outside Spec: for a refused program the runners for tests say `nano: program refused` and exit with 4.

## 6. The headline files

```diff
# Main/CleanStop.lean
-/-- a run has only one end: two halted states reached from the same start are equal. So the end that a theorem below
+/-- a run arrives at the return address for the first time only once: two states that a run from the same start arrives in are equal. So the end that a theorem below
-theorem end_unique {machine : Machine} {startState end1 end2 : machine.State} (h1 : Runs machine startState end1)
-    (n1 : Halted machine end1) (h2 : Runs machine startState end2) (n2 : Halted machine end2) : end1 = end2 := by
-  induction h1 with
-  | stop =>
-    cases h2 with
-    | stop => rfl
-    | step hs _ => unfold Halted at n1; rw [n1] at hs; cases hs
-  | step hs _ ih =>
-    cases h2 with
-    | stop => unfold Halted at n2; rw [n2] at hs; cases hs
-    | step hs' h2' => rw [hs] at hs'; cases hs'; exact ih n1 h2'
+theorem end_unique {machine : Machine} {address : UInt64} {startState end1 end2 : machine.State} (h1 : RunsTo machine address startState end1)
+    (h2 : RunsTo machine address startState end2) : end1 = end2 := h1.unique h2
```

The end that a theorem gives is the end the caller sees: said with the first arrival, not with "cannot go on". `endsWith_finishes` is shorter: `EndsWith` and `Finishes` now say the same.

```diff
# Main/CleanStop.lean
-    (Finishes machine startState call out finishState) ∧
-      (((machine.observe finishState).register machine.mapping.status = 0) ∨
-        ((machine.observe finishState).register machine.mapping.status = 1)) := by
-  obtain ⟨r, pc, st, rest⟩ := h
-  refine ⟨⟨r, pc, by rw [st]; exact ok_ne_oom out, rest⟩, ?_⟩
-  rw [st]; split
-  · exact .inr rfl
-  · exact .inl rfl
+    Finishes machine startState call out finishState := h
```

A step of a proof; no statement changes.

```diff
# Main/Joint.lean
-* the machine code compiled from `src` finishes as `CompileCorrect` promises (`Finishes`: returns, no out-of-memory
-  flag, `v` in the output block and its length in the length register, other memory unchanged, kept registers kept,
-  configured, halted (no step at the finish)) whenever `o`'s main has the value `v`;
+* the machine code compiled from `src` finishes as `CompileCorrect` promises (`Finishes`: returns, reports success
+  (status 0), `v` in the output block and its length in the length register, other memory unchanged, kept registers kept,
+  configured) whenever `o`'s main has the value `v`;
```

Comment only.

```diff
# Main/CleanStop.lean
-* `nano_stop_capacity`: at the capacity, a clean stop with status −2;
-* `nano_stop_memory`: with too little work memory, a clean stop with status −1;
+* `nano_stop_capacity`: at the capacity, a clean stop with status −105;
+* `nano_stop_memory`: with too little work memory, a clean stop with status −12;
-* `nano_outcome_full`: the same as one list of ends, each with its state; an output longer than its block is a clean stop with status −3.
+* `nano_outcome_full`: the same as one list of ends, each with its state; an output longer than its block is a clean stop with status −34.
-/-- a normal end is what the headline calls `Finishes`; its status is 0 or 1, so none of −1, −2 and −3 -/
+/-- a normal end is what the headline calls `Finishes`; its status is 0, so none of −12, −105 and −34 -/
-semantics stops at the buffer capacity on this input (`NoCap` fails), then the run returns to the caller with status −2
+semantics stops at the buffer capacity on this input (`NoCap` fails), then the run returns to the caller with status −105
-returns to the caller with status −1 and output length 0. It changes no byte outside the work block, so the output
+returns to the caller with status −12 and output length 0. It changes no byte outside the work block, so the output
-* it has too little work memory, and stops cleanly with status −1;
-* it hits the buffer capacity, and stops cleanly with status −2;
+* it has too little work memory, and stops cleanly with status −12;
+* it hits the buffer capacity, and stops cleanly with status −105;
-  the run ends with `out` there and status 0 or 1 (`EndsWith`, `endsWith_finishes`). If not, it stops cleanly with status −3: the output block is as before.
+  the run ends with `out` there and status 0 (`EndsWith`, `endsWith_finishes`). If not, it stops cleanly with status −34: the output block is as before.
-/-- **THE RIGHT ANSWER OR A VISIBLE STOP.** Every correctly started run returns to the caller, and either ends with the output that main denotes and status 0 or 1,
-or stops cleanly with no output: with status −3 if the output is longer than its block, else with status −2 or −1. No case is left open. -/
+/-- **THE RIGHT ANSWER OR A VISIBLE STOP.** Every correctly started run returns to the caller, and either ends with the output that main denotes and status 0,
+or stops cleanly with no output: with status −34 if the output is longer than its block, else with status −105 or −12. No case is left open. -/
-/-- **every run, where no list can be full**: `nano_outcome` without the case of status −2 -/
+/-- **every run, where no list can be full**: `nano_outcome` without the case of status −105 -/
-/-- **the right answer or a visible stop, where no list can be full**: `nano_outcome_full` without the case of status −2 -/
+/-- **the right answer or a visible stop, where no list can be full**: `nano_outcome_full` without the case of status −105 -/
```

```diff
# Main/JointCloseRV.lean
-/-- **the memory stop on Sail RISC-V** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −1,
+/-- **the memory stop on Sail RISC-V** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −12,
-/-- **every run on Sail RISC-V** (`Joint.nano_outcome_nf`): a clean stop with status −1, or the
-output main denotes: in the output block if it fits, else a clean stop with status −3 -/
+/-- **every run on Sail RISC-V** (`Joint.nano_outcome_nf`): a clean stop with status −12, or the
+output main denotes: in the output block if it fits, else a clean stop with status −34 -/
-or stops cleanly, with status −3 if that output is longer than its block, else with status −1 -/
+or stops cleanly, with status −34 if that output is longer than its block, else with status −12 -/
```

```diff
# Main/JointCloseDM.lean
-/-- **the memory stop on DeepMind ARM** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −1,
+/-- **the memory stop on DeepMind ARM** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −12,
-/-- **every run on DeepMind ARM** (`Joint.nano_outcome_nf`): a clean stop with status −1, or the
-output main denotes: in the output block if it fits, else a clean stop with status −3 -/
+/-- **every run on DeepMind ARM** (`Joint.nano_outcome_nf`): a clean stop with status −12, or the
+output main denotes: in the output block if it fits, else a clean stop with status −34 -/
-or stops cleanly, with status −3 if that output is longer than its block, else with status −1 -/
+or stops cleanly, with status −34 if that output is longer than its block, else with status −12 -/
```

```diff
# Main/JointCloseX86.lean
-/-- **the memory stop on Kraken x86-64** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −1,
+/-- **the memory stop on Kraken x86-64** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −12,
-/-- **every run on Kraken x86-64** (`Joint.nano_outcome_nf`): a clean stop with status −1, or the
-output main denotes: in the output block if it fits, else a clean stop with status −3 -/
+/-- **every run on Kraken x86-64** (`Joint.nano_outcome_nf`): a clean stop with status −12, or the
+output main denotes: in the output block if it fits, else a clean stop with status −34 -/
-or stops cleanly, with status −3 if that output is longer than its block, else with status −1 -/
+or stops cleanly, with status −34 if that output is longer than its block, else with status −12 -/
```

Comments only: the new numbers.

The headline theorems keep their words. The words `StartCorrect`, `Finishes`, `StopsWith` and `EndsWith` in them now have the new meaning: `RunsTo`, without `Halted`.

## State (2027-01-01)

* These lines are in the tree of this branch, `keep_round1_optionbuild`; the owner said yes to the push in the chat of this work.
* Proved with exactly these lines, without `sorry`: the headline and the theorems about clean stops (`Main/`), the closing theorems for RISC-V, ARM and x86-64, the root library, the start witnesses, and every theorem named above under "Can be met" and "Planted".
* Axioms: Lean's three standard ones; on RISC-V also those of the Sail model (77 together).
* Doppio, another proof checker, accepts the headline and the closing theorems for ARM and x86-64. It declines RISC-V, because of the Sail model's axioms.
