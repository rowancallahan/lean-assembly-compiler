# Numbers (`Nat` with + - * / %): every changed line of the statements

Compared with the Lean 4.37 version 9c6ccba35 (keep_round1_memory, whose headline wording the owner has approved). `-` is the old line, `+` the new one. **No file in `Spec/` changes.**

## 1. The headline theorem: one line more

`Joint.nano_theorem` (Main/Joint.lean). Nothing else in it changes.

```diff
         ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
+          (UsesNat src = true → NoBig src input) ∧
           (StartCorrect machine startState call compiled.code input) ∧
           (memoryNeeded compiled input ≤ call.workLength)) →
         ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
```

In words: if the program adds or multiplies `Nat`s, then no number gets to 2^64 on this input. For every other program the line is true by itself.

The same line, and only it, comes into:
`nano_theorem_loaded`, `nano_theorem_rv`, `nano_theorem_dm`, `nano_theorem_x86`,
`nano_theorem_lean`, the three older forms with `NoCap` (`_rv_noCap`, `_dm_noCap`, `_x86_noCap`),
`nano_theorem_compiled`, `_loaded`, `_rv`, `_dm`, `_x86`, and the same statement in `JointTypes` and `AcceptPin`. `ev_exists` and `out_exists` (an output exists) get `NoBig src inp` itself.

The two new words (Nano/Expr/Entry.lean, Nano/Main/NatStop.lean):

```diff
+/-- the program `t` has `+` or `*` on `Nat`s: read from its text, as the compiler reads it -/
+def UsesNat (t : List UInt8) : Bool :=
+  match ((lexN t).bind DsSpec.ds).bind refParse with
+  | some p => p.any fun d => !nb d.body
+  | none => false
+/-- the program `t` on the input `inp` computes no `Nat` of 2^64 or more, however long its lists may become -/
+def NoBig (t inp : List UInt8) : Prop := ∀ p, pOf t = some p → ¬ BigNat p inp
+/-- the meaning stops for a number of 2^64 or more, if lists may be long enough -/
+def BigNat (p : List DefA) (inp : List UInt8) : Prop := ∃ κ, Sem κ p inp = .error .big
```

`nb` says that a def has neither of the two operations. `-`, `/`, `%` cannot make a large number from smaller ones.

## 2. Every run has an end: one more way to stop

`nano_outcome`, `nano_outcome_rv`, `_dm`, `_x86`:

```diff
         ((call.workLength < memoryNeeded compiled input) ∧ (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
+        ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith machine bigStatus startState call finishState)) ∨
```

`nano_outcome_full` and its three forms get the same line, with the one `finishState` of that theorem. New: `nano_stop_big` and its forms `_rv`, `_dm`, `_x86`: if a number
gets to 2^64 and there is enough memory, the run stops with status -75, output length 0, and only the work block is changed.

```diff
+/-- −75, Linux's `EOVERFLOW` negated -/
+def bigStatus : UInt64 := 0xFFFFFFFFFFFFFFB5
```

`nano_stop_capacity` (a full list, -105; cannot happen on the three machines) gets the line of section 1 as a condition.

## 3. What nano says the program means for Lean (`ExprSpec`)

The term for `a + b` on `Nat`s, the same as Lean's elaborator writes:

```diff
+abbrev NatOp (op : Nat) : Prop := op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 9 ∨ op = 10
+def binName (op : Nat) : String :=
+  if op = 1 then "HAdd.hAdd" else if op = 2 then "HSub.hSub" else if op = 3 then "HMul.hMul" else if op = 9 then "HDiv.hDiv" else "HMod.hMod"
+def binN (op : Nat) (a b : X) : X :=
+  let (i, j) := if op = 1 then ("instHAdd", "instAddNat") else if op = 2 then ("instHSub", "instSubNat")
+    else if op = 3 then ("instHMul", "instMulNat") else if op = 9 then ("instHDiv", "Nat.instDiv") else ("instHMod", "Nat.instMod")
+  let N := X.c "Nat" []
+  apps (.c (binName op) [0, 0, 0]) [N, N, N, apps (.c i [0]) [N, .c j []], a, b]
```

`annot` and `emit` get one case for it each, and `reserved` (names no program may define) gets `"instSubNat"`. The compiler refused that name before, too.

The value of these terms (Nano/Expr/Eval.lean, Correct.lean): Lean's own operators, however large the number.

```diff
+def binNV (f : String) (a b : Nat) : Option Nat :=
+  match f with
+  | "HAdd.hAdd" => a + b | "HSub.hSub" => a - b | "HMul.hMul" => a * b | "HDiv.hDiv" => a / b | "HMod.hMod" => a % b | _ => none
+  | binN {env n ls t1 t2 t3 i a b x y z} : binNV n x y = some z → Ev P env a (.n x) → Ev P env b (.n y) →
+      Ev P env (apps (.c n ls) [t1, t2, t3, i, a, b]) (.n z)
```

## 4. What nano accepts (`ParSpec`)

```diff
+def natNd (op : Nat) (a b : Nd) : Option Nd :=
+  if op = 1 then some (.prim 11 [a, b]) else if op = 2 then some (.prim 12 [a, b]) else if op = 3 then some (.prim 13 [a, b])
+  else if op = 9 ∨ op = 10 then some (.pair [.bin op a b]) else none
-  else if ta.join tb = some (.s .b8) then some (byteOp op a b, .s .b8) else none
+  else if ta.join tb = some (.s .b8) then some (byteOp op a b, .s .b8)
+  else if isNum tb ∧ ta.join tb = some (.s .nt) then (natNd op a b).map fun e => (e, .s .nt) else none
-        if isU ta || ta == .s .b8 then
+        if isNum ta then
```

In words: an operator between two `Nat`s was refused; now `+ - * / %` are accepted. `UInt64.toNat`, `.toUInt64` and `.size` as `Nat` are NOT in this step.

**A fault found on the way, and corrected** (`OpSpec`, how nano reads `-a` and `UInt64.add a b`; M is 2^64 - 1):

```diff
-    `- E`            is  `( E * M )`
+    `- E`            is  `( E - 1 ^^^ M )`
-    `UInt64.add A B`  is  `( A + B )`
+    `UInt64.add A B`  is  `( ( A &&& (M : UInt64) ) + B )`
```

The values are the same (`neg_eq`, `and_eq`). The old form was also a product or a sum of `Nat`s, so nano accepted `-n` and `UInt64.add n 3` for a `Nat` `n`, which Lean refuses; for `UInt8` it
accepted `UInt64.add b b` even before this step. `^^^` and `&&&` with M exist only for `UInt64`, and no operator takes a `UInt64` and another type, so all of these are refused now.

## 5. When the meaning stops (`Sem`)

```diff
-inductive Stop | cap | stuck
+inductive Stop | cap | stuck | big
+  | 11, [.w a, .w b] => if a.toNat + b.toNat < 2 ^ 64 then .ok [.w (a + b)] else .error .big
+  | 12, [.w a, .w b] => .ok [.w (if a < b then 0 else a - b)]
+  | 13, [.w a, .w b] => if a.toNat * b.toNat < 2 ^ 64 then .ok [.w (a * b)] else .error .big
```

So the stop comes exactly when the sum or the product is 2^64 or more, never earlier.

## 6. The stored prelude

Three theorems more in the prelude that con-leche checks (Testing/denotes_real/NanoPrelude.lean), each proved by Lean there. The last two are for the next step.

```diff
+theorem br_subn : ∀ a b : Nat, a - b = Nat.sub a b
+theorem br_toNat : ∀ a : Nat, (UInt64.ofNat a).toNat = a % 18446744073709551616
+theorem br_toU64 : ∀ a : Nat, Nat.toUInt64 a = UInt64.ofNat a
```

## 7. A limit to know

A routine written by hand is refused if it, or a def in front of it in the file, has `+` or `*` on `Nat`s. Without this, the two stops (full list, large number) could come in another order than in the
program without the routine.

## 8. Beside the headline, for one named program (Main/Side/NatWitness.lean): the three statements as pinned

New; no recorded statement changes.

```
NatWitness.noBig_iff :
∀ {input : List UInt8}, input.length < 2 ^ 64 → (ExprSpec.NoBig NatWitness.src input ↔ input.length ≤ 64)
```

```
NatWitness.answers :
∀ {machine : Proven.Top.Machine} {ld : machine.State → Proven.Top.Call → List UInt8 → List UInt8 → Prop}
  {compile : NanoMain.SrcC → Option Proven.Top.Alloc.CompiledA} {compiled : Proven.Top.Alloc.CompiledA} {input : List UInt8}
  {startState : machine.State} {call : Proven.Top.Call},
  NanoMain.CompileOutcome machine ld compile →
    compile { text := NatWitness.src } = Option.some compiled →
      Proven.Top.StartCorrect machine startState call compiled.code input →
        ld startState call compiled.code input →
          Proven.Top.Alloc.memoryNeeded compiled input ≤ call.workLength →
            (NatWitness.m input).length ≤ call.outputLength →
              input.length ≤ 64 → ∃ (finishState : machine.State), NanoMain.EndsWith machine startState call (NatWitness.m input) finishState
```

```
NatWitness.stops :
∀ {machine : Proven.Top.Machine} {ld : machine.State → Proven.Top.Call → List UInt8 → List UInt8 → Prop}
  {compile : NanoMain.SrcC → Option Proven.Top.Alloc.CompiledA} {compiled : Proven.Top.Alloc.CompiledA} {input : List UInt8}
  {startState : machine.State} {call : Proven.Top.Call},
  NanoMain.CompileOutcome machine ld compile →
    compile { text := NatWitness.src } = Option.some compiled →
      Proven.Top.StartCorrect machine startState call compiled.code input →
        ld startState call compiled.code input →
          Proven.Top.Alloc.memoryNeeded compiled input ≤ call.workLength →
            64 < input.length → ∃ (finishState : machine.State), NanoMain.StopsWith machine NanoMain.bigStatus startState call finishState
```
