# `+ - * / %` on `Nat`: what the owner decides, on one page
Against Lean 4.37, 9c6ccba35. Nothing in `Spec/` changes. All lines in full: NAT_STATEMENTS.md.

| | old | new |
|---|---|---|
| 1. headline, one condition more (**approved 2026-12-31**) | `(NoCap src input) ∧ (StartCorrect ..) ∧ ..` | `(NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧ (StartCorrect ..) ∧ ..` |
| 2. how a run can end | -12 ∨ (list full) ∨ an output | -12 ∨ `((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith machine bigStatus ..))` ∨ (list full) ∨ an output |
| 3. the term for Lean (`ExprSpec`) | none for two `Nat`s | `@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b`, and the same for `- * / %` |
| 4. what is accepted (`ParSpec.binTy`) | `.. else none` | `.. else if isNum tb ∧ ta.join tb = some (.s .nt) then (natNd op a b).map fun e => (e, .s .nt) else none` |
| 5. when the meaning stops (`Sem`) | `inductive Stop \| cap \| stuck` | `inductive Stop \| cap \| stuck \| big`; `a + b`: `if a.toNat + b.toNat < 2 ^ 64 then .ok [.w (a + b)] else .error .big`; `a * b` the same |
| 6. how `-a` is read (`OpSpec`) | `( E * M )` | `( E - 1 ^^^ M )`, M = 2^64 - 1 |
| 7. how `UInt64.add A B` is read, all ten names | `( A + B )` | `( A + B &&& M )` in the release before this one; with the numbers `( ( A &&& (M : UInt64) ) + B )` |

In the three theorems for RISC-V, ARM and x86-64 line 1 has no `NoCap`: there it is proved.

**In plain words**
1. The theorem promises Lean's answer, if no number in the program gets to 2^64 on this input. For a program that does not add or multiply `Nat`s the condition is true by itself.
2. There is one more way for a run to end: it stops, says -75 and writes nothing. It is proved that this happens only if a number really gets to 2^64, and only in programs that add or multiply `Nat`s.
3. nano says of `a + b` exactly what Lean says: Lean's own `+` on `Nat`, without a limit. So the limit is never hidden in the meaning.
4. The five operators between two `Nat`s were refused and are now accepted; a `Nat` and a `UInt64` together are still refused.
5. The stop comes exactly when a sum or a product is 2^64 or more. `a - b` below zero is 0, `x / 0` is 0 and `x % 0` is `x`, as in Lean.
6. and 7. A repair. nano accepted `UInt64.add b c` for two `UInt8`s, and with this step also `-n` for a `Nat`; Lean refuses both. The values of accepted programs do not change (`neg_eq`, `and_eq`).
   Why 7 has two forms: the first refuses a named operator to the LEFT of a shift in the same formula or comparison (`UInt64.add a b + (b <<< 2)`), which was accepted before; a `let` for the first part
   helps. The second refuses nothing that was accepted (1,190 texts: 714 before, all of them still, 84 more, all equal to Lean's). It costs time in the finished program, for the ten names only (`a + b` costs nothing more): about 34 RISC-V instructions for each use, the first form 13 (a loop of 100,000 steps with two of them: 17 instructions a step before the repair, 43, 85).

**Beside it, proved for a named program** (Main/Side/NatWitness.lean): its numbers stay below 2^64 on exactly the inputs of at most 64 bytes; there it gives Lean's answer, on every longer input it stops with -75.

**How the cost of 7 could go away later** (estimate, nothing built): the reading rules stay as they are, and the code generator leaves out `x &&& (2^64 - 1)` and the call of a def that only gives back its argument (`def @`). Both change
no value, so it is an optimisation with a small proof of its own (`and_eq`, and one step of the meaning of a call), and no statement changes. It would take the whole cost away, for `let x : UInt64 := E` too. No program we have uses the ten names.

**The owner's answers** (2027-01-01, given in the coordinating session and passed on from there)
* 2 to 5, asked "May nano accept + - * / % on Nat, if a program stops with error -75 as soon as a number reaches 2^64?": "Yes accept them, but we might need to add big numbers soon so we can work and increase nat size". The plan for that: BIG_NAT.md.
* 6 and 7: "Repair now, better later": the release before this one has the first form of 7, this branch the second.
