# What changes in Spec: the whole difference

Compared with `7c6dc6945` (keep_round1_lists): `Spec/`, `Testing/x86/Spec/`, the headline files in `Main/` and `headline_statements.txt`. Nothing else in them changes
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
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
-      KeptRegisters machine startState finishState ∧ machine.configured finishState ∧
-      Halted machine finishState
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

```diff
# Spec/Loader.lean
-    ∃ finishState, Runs machine startState finishState ∧
-      (machine.observe finishState).programCounter = call.returnAddress ∧
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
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

In the four statements, the one word `RunsTo` stands for three lines: it ran, it is at the return address, it cannot go on.

```diff
# Spec/Alloc.lean
-`oomFlag` exactly when the run is out of memory. -/
+`oomFlag` exactly when the run is out of memory. (Weaker than `RunsTo`: some run ends there, not that it is the first time.) -/
-/-- Correct (what comes out): with enough memory the code returns with the right output and no flag. -/
+/-- Correct (what comes out): with enough memory the code returns with the right output and no flag. (`Runs`: as above.) -/
-(5) the finish state is Halted -/
+(5) the run ends when it arrives at the return address for the first time -/
-the output block and the work block may change, (5) the finish state is Halted -/
+the output block and the work block may change, (5) the run ends when it arrives at the return address for the first time -/
```

Comment only. The two `Weak` statements keep their old wording: they are weaker on purpose and follow from the others.

* Can be met: `riscv_return_nop`, `arm_return_nop`, `x86_return_nop` (a start with an instruction of the caller at the return address); `copy_runs` (a whole run on x86-64 from such a start).
* Planted: `second_visit_out` (a run that passes the return address and comes back later: the old words accept its end, `RunsTo` does not).

## 2. The alignment of the return address (F1)

Each machine states which return addresses its callers can have: every address on x86-64, multiples of 4 on ARM and RISC-V (as until now).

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
+  returnAlignment := 4
```

* Can be met: `x86_start_odd` (a correct start on x86-64 that returns to an odd address).
* No conclusion changes, so there is nothing to plant. On x86-64 the theorem now covers more callers.

## 3. An output that does not fit its block (new lines, not seen by the owner yet)

Until now Spec said nothing at all about this case. Now: the code returns, says so, and leaves the output block and all other memory outside the work block alone.

```diff
# Spec/Alloc.lean
+/-- The reported value for an output that is longer than its block. -/
+def outputFlag : UInt64 := 0xFFFFFFFFFFFFFFFD
+
```

The number that is reported: -3.

```diff
# Spec/Alloc.lean
+/-- The output does not fit its block: the code returns, reports this (or that it is out of memory) and length 0, and changes
+no memory outside the work block. -/
+def CompileReports {P : Type} [Program P] (machine : Machine) (compile : P → Option CompiledA) : Prop :=
+  ∀ {α β : Type} (program : P) (compiled : CompiledA) (f : α → β) (encodeInput : α → List UInt8)
+    (encodeOutput : β → List UInt8) (argument : α) (startState : machine.State) (call : Call),
+    compile program = some compiled →
+    Computes program f encodeInput encodeOutput →
+    StartCorrect machine startState call compiled.code (encodeInput argument) →
+    call.outputLength < (encodeOutput (f argument)).length →
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
+      (machine.observe finishState).register machine.mapping.status =
+        (if call.workLength < memoryNeeded compiled (encodeInput argument) then oomFlag else outputFlag) ∧
+      (machine.observe finishState).register machine.mapping.outputLength = 0 ∧
+      (∀ address, Outside address (call.workAddress, call.workLength) →
+        (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

If the output is longer than its block, the code returns to the caller with -3 (or with -1 if the work memory was too small as well), reports length 0, and has changed no memory outside the work block.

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
+    call.outputLength < (encodeOutput (f argument)).length →
+    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
+      (machine.observe finishState).register machine.mapping.status =
+        (if call.workLength < memoryNeeded compiled (encodeInput argument) then oomFlag else outputFlag) ∧
+      (machine.observe finishState).register machine.mapping.outputLength = 0 ∧
+      (∀ address, Outside address (call.workAddress, call.workLength) →
+        (machine.observe finishState).memory address = (machine.observe startState).memory address) ∧
+      KeptRegisters machine startState finishState ∧ machine.configured finishState
```

The same for machines that also ask for page permissions (ARM, x86-64).

* Can be met: `compileC_long`, `compileNano_long`, `compileNanoX86_long` (the copy program, any input that is not empty, an output block of no bytes: the start exists and the run ends with -3).
* Planted: `compileC_other_refused`, `compileNano_other_refused`, `compileNanoX86_other_refused` (the same statement with 0, "all is well", or with -1, "out of memory", in place of -3 is false).
* Not covered: when the work memory is too small and the output **would** fit, `CompileRuns` still allows half an answer in the output block. Nano leaves it alone (`nano_stop_memory`), but Spec does not say so. This was not asked for.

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

* It protects **only the listed programs**. Every other program may still be refused, or be said to need too much memory. A compiler that knows these four and nothing else would pass.
* It says nothing about what the code does. So it always stands beside `CompileCorrect`: `compileC_correct_serves`, `compileNano_correct_serves`, `compileNanoX86_correct_serves` state both together.
* Can be met: those three theorems; `compileC_ends`, `compileNano_ends`, `compileNanoX86_ends` (each program really runs in that memory and ends with its answer).
* Planted: `refuses_all_out`, `any_code_out` (the two empty compilers above), `..._wrong_refused` (a wrong meaning beside a text), `planted_copy` (a tenth of the memory per byte is not enough).

## 5. The headline files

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

The end that a theorem gives is the end the caller sees: said with the first arrival, not with "cannot go on".

```diff
# Main/CleanStop.lean
-  obtain ⟨r, pc, st, rest⟩ := h
-  refine ⟨⟨r, pc, by rw [st]; exact ok_ne_oom out, rest⟩, ?_⟩
+  obtain ⟨r, st, rest⟩ := h
+  refine ⟨⟨r, by rw [st]; exact ok_ne_oom out, rest⟩, ?_⟩
```

A step of a proof; no statement changes.

```diff
# Main/Joint.lean
-  configured, halted (no step at the finish)) whenever `o`'s main has the value `v`;
+  configured) whenever `o`'s main has the value `v`;
```

Comment only.

The headline theorems keep their words. The words `StartCorrect`, `Finishes`, `StopsWith` and `EndsWith` in them now have the new meaning: `RunsTo`, without `Halted`.

## State when this was written (2026-12-31, 22:20 UTC)

* Proved for RISC-V with these exact lines: 1, 2 and 3 (`C_correctLO`, `C_runsO`, `C_reportsO`). 4 was proved for RISC-V before 2 and 3 came in; it is being built again.
* Proved with these exact lines, for no particular machine: `second_visit_out`, `refuses_all_out`, `any_code_out`.
* Proved before 2 and 3 came in: `riscv_return_nop`, `x86_return_nop`, `copy_runs`, `planted_copy`, `compileC_wrong_refused`.
* Written, NOT yet proved with these lines: everything for ARM and for the x86-64 compiler, `x86_start_odd`, the `..._long`, `..._other_refused` and `..._correct_serves` theorems, the headline files.
* `headline_statements.txt` is not renewed yet.
