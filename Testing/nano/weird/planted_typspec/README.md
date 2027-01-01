# Planted-mutation regression: TypSpec.opnd's struct-update type gate

Per the coordinator's request (round twelve follow-up), this is a fixed planted-bug test for the
safety gate that makes the blind, pre-type `{ p with f := v }` rewrite (`DotSpec.go`, marked with
token 104) safe: `Nano/Lexer/TypSpec.lean`'s `opnd` function, case `k = LW`, requires
`want s = c` (the value's real declared type, looked up from the environment, must equal the
statically expected type) before resolving any field of the update. There is a SECOND, redundant
check at the same commit: `TypSpec.done`'s generic `norm (want s) ≠ norm t` comparison, applied to
every completed operand regardless of which branch produced it.

**Both checks had to be removed together to produce a wrong accept** — removing either one alone
left the program correctly refused, because the other still caught it. (An even simpler test,
reading the mismatched field directly rather than through a typed function argument, does NOT
show the bug even with both checks removed: the update-expression's real type stays tracked as the
base variable's type `c` throughout nano's environment, so a direct `.y` field read on a value
actually typed `B` naturally fails — B has no `y` field. The hole only shows up once the
mis-ascribed value crosses into a context with its OWN independent type expectation, such as a
function parameter declared `A`, which re-interprets B's raw 2-word layout as A's.)

## Files
- `mismatched.src`: two structures `A{x,y:UInt64}` / `B{x,z:UInt64}`, `let a : A := { b with x := .. }`
  where `b : B`, then `readY a` (a function declared to take `A`, reading `.y`).
- `control.src`: the same shape, but `{a1 with x := ..}` where `a1` is genuinely type `A` — must stay
  accepted, to prove the test's harness/shape itself is supported (the coordinator's "control first"
  methodology: a refusal only means something if the matching-type sibling is accepted).
- `ins.txt`: input bytes `1 0..0 2 0..0 99 0..0` (b.x=1, b.z=2, new x=99).
- `lean_reference.lean`: confirms real Lean 4.35.0-rc3 rejects `mismatched.src`'s construction
  outright ("Fields missing: `y`").

## Current (unmutated) result, both checks in place
- `mismatched.src`: refused, stage `desugar`. Correct.
- `control.src`: accepted, value `2` (= `a1.y`). Correct.

## Planted mutation and result
Remove BOTH of:
1. `Nano/Lexer/TypSpec.lean`, `opnd`'s `k = LW` case: the line `if want s ≠ c then none else`.
2. `Nano/Lexer/TypSpec.lean`, `done`: the line `if want s ≠ 0 ∧ norm (want s) ≠ norm t then none else`.

Rebuild the rule-checker (`Testing/nano/v2self/numrule/check.lean`, via a `chk.sh`-style lakefile
pointed at the mutated source) and re-run both files:
- `mismatched.src`: **WRONGLY ACCEPTED, value `2`** — but `2` is `b.z`, not any genuine `A.y` (real
  Lean has no such value at all, confirmed above). nano's raw 2-word struct representation lets `B`'s
  second field leak through as `A`'s second field once both ascription-time checks are gone.
- `control.src`: still accepted, value `2` (unaffected, as expected — the control never depended on
  either removed check).

This confirms both lines are load-bearing, independently of each other, and that this exact
planted mutation is an effective regression guard against either one being weakened unnoticed in
the future. Reproduce by diffing the two lines out of a checkout, rebuilding `check` via
`Testing/nano/nat4/chk.sh`-style setup (point its `srcDir` at the mutated checkout), and running
`check list.txt ins.txt` on both files.
