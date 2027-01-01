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
| 7. how `UInt64.add A B` is read, all ten names | `( A + B )` | `( A + B &&& M )` |

In the three theorems for RISC-V, ARM and x86-64 line 1 has no `NoCap`: there it is proved.

**In plain words**
1. The theorem promises Lean's answer, if no number in the program gets to 2^64 on this input. For a program that does not add or multiply `Nat`s the condition is true by itself.
2. There is one more way for a run to end: it stops, says -75 and writes nothing. It is proved that this happens only if a number really gets to 2^64, and only in programs that add or multiply `Nat`s.
3. nano says of `a + b` exactly what Lean says: Lean's own `+` on `Nat`, without a limit. So the limit is never hidden in the meaning.
4. The five operators between two `Nat`s were refused and are now accepted; a `Nat` and a `UInt64` together are still refused.
5. The stop comes exactly when a sum or a product is 2^64 or more. `a - b` below zero is 0, `x / 0` is 0 and `x % 0` is `x`, as in Lean.
6. and 7. A repair. nano accepted `UInt64.add b c` for two `UInt8`s, and with this step also `-n` for a `Nat`; Lean refuses both. The values of accepted programs do not change (`neg_eq`, `and_eq`).
   What 7 costs: nano refuses a number without a type to the left of a shift, and M is one. So a named operator to the LEFT of a shift in the same formula or comparison is refused now, and was accepted
   before: `UInt64.add a b + (b <<< 2)`, `UInt64.shiftLeft a 1 + UInt64.shiftLeft b 2`. A `let` for the first part helps; to the right of the shift, or alone, nothing changes.

**Beside it, proved for a named program** (Main/Side/NatWitness.lean): its numbers stay below 2^64 on exactly the inputs of at most 64 bytes; there it gives Lean's answer, on every longer input it stops with -75.

**Open, for a later version:** line 7 without this loss. `UInt64.add A B` as `( ( A &&& (M : UInt64) ) + B )`: of 1,190 texts 714 were accepted before the repair; line 7 as above loses 104 of them, this form none, and it
accepts 84 more; Lean proves all 798 equal. Tried as text; proved for the two stages `OpSound` and `DsTok` (Testing/nano/nat4/op_typed_m.patch), the compiler with it was never finished. It costs a call at run time for each named
operator, not measured. Another form: `@ ( A op B )`, `@` the identity on `UInt64`, tried by MEMORY-SHARE.

**The questions:** are 2 to 5 all right? Are 6 and 7?
