# `Nat` as a type (step 3 of NAT_PLAN.md): the rule and what must be trusted

**Rule 3 and the order 3a to 3d are approved by the coordinating session (2026-12-28), with the conditions in 3a to 3e below. Nothing is built.** Base will be the combined structures sha. The owner released steps 3 and 4 on 2026-12-28.

## What a user can write

`Nat` may be the type of a parameter, a result and a tuple field. `let k := 3` is a `Nat` already today; it may now also be passed on, returned and stored.
`<`, `>`, `<=`, `==`, `=`, `≤` … work on two `Nat`s, and so does `match k with | 0 => … | 5 => … | _ => …`.
The `n` of `| n + 1 => …` may be used as a value. **No arithmetic**: `n + 1` as an expression stays refused until step 4.

    def pick (n : Nat) (a b : UInt64) : UInt64 := if n < 10 then a else b
    def f : Nat → Nat → UInt64 → UInt64
      | 0, lim, a => a
      | n + 1, lim, a => if n == lim then a else f n lim (a + 1)

## No program stops because of this step

Every `Nat` is a number in the text (refused from 2^64 on), a length (`len'`, below 2^64), or the counter of a loop, which only gets smaller.
So **`NoCap` does not change in step 3**. It grows by "no number reached 2^64" in step 4, with the checked operators; the entry in OWNER_REVIEW.md belongs there.

## The rule

1. **The parser keeps `Nat` and `UInt64` apart.** It already has a type `Nat` for expressions (`len' x`). New: it is the type of parameters and results too, and **`let k := 3` gives `k` the type `Nat`
   in the parser**; until now the parser called it a word and the number rule corrected that later. Two sides of a comparison, two branches of an `if` and an argument must have equal types; a plain number fits both.
2. **The number rule (`NumSpec`) no longer knows `Nat`.** What stays is its real subject: when a plain number may still wait for its type. The list of `Nat` variables per def goes away, in the rule, its code,
   the emitter and the proofs. (The first draft had it the other way round, the parser blind and the number rule with all types, as in the prototype NAT1. That needed more trusted text.)
3. **Which `Nat` is the counter.** Today: the one `Nat` in the type. Now there can be several. The counter is the parameter at the place where the clauses have `0` and `k + 1`; both clauses must have it at the same place.
   * a. Exactly one place has `0` in one clause and `k + 1` in the other. Refused: two such places (`| 0, 0` with `| n + 1, m + 1`), a number at any other place, a second `Nat` bound by `_ + 1`.
   * b. In every recursive call the argument at the counter's place is exactly the clause's predecessor, by its slot and not only by its name. Refused: `f lim n a` (swapped), `lim` at the
     counter's place, a number there, and a name that a `let` or a `fun` has bound again.
   * c. `match n with | 0 => … | k + 1 => …` as the def's body: `n` must be the counter's parameter. A match on another `Nat` is only the plain match on a value (numbers and `_`).
   * d. The types stage has one code for every plain type, so **only the parser's types keep a `Nat` out of a `UInt64` field**. Before part 3c a pair with a `Nat` in it is refused, also if it comes from a structure.
   * e. For every program without a second `Nat` the machine code is the same byte for byte, the compiler's own source included.
4. The counter's argument in a call, if the counter is not the first parameter: a number, `len' x`, or (new) a variable. Still no `if` or `let` there.
5. Refused as before: operators and shifts on `Nat`, `Nat` mixed with `UInt64`, a structure's field of type `Nat`.

## Trusted definitions that change

| file | definition | change |
|---|---|---|
| `ParSpec` | `Ty.join`, `tyMatch`, `tyOk` | a plain number fits `Nat` as it fits `UInt64` |
| | `tyLet` (new) | the type a `let` gives its variable: a plain number is a `Nat`; `tyShape` stays for tuples |
| | `pExpr` (`if`) | the two sides of a comparison: both `UInt64` or both `Nat` |
| | `cntOk` | rule 4 |
| | `pDef` | no refusal of a plain `Nat` (still of a tuple with one); the counter's place from the first clause (rule 3) |
| `NumSpec` | `T`, `fit`, `join`, `opT`, `ty`, `tys`, `numOkD`, `numOkP` | **shorter**: `Nat` and the slot lists leave |
| `ExprSpec` | `natE`, `emit`, `emitDef`, `emitAll` | the type of a variable and a call comes from the parser's types; `natList` leaves |
| `FunSpec`, `CtrSpec`, `DsSpec` | `hasNat`, `plusP`, the clause forms | with several `Nat`s: which def is a loop, which clause is the step clause |
| `bridge/…/Gen/Prog.lean` | `genDef`, `loopShape` | parameter types; the counter's variable in the step clause |

Not touched: `Spec/`, `Sem` (`SemCore`: slot 0 already holds `n` in the step clause), the code generator's output for today's programs, the headline statements, `NoCap`, `TypSpec` (a plain type has one code).

## In parts that merge alone

| part | content |
|---|---|
| 3a | `Nat` parameters and results, comparisons, number patterns; the counter found by its clauses |
| 3b | the `n` of `\| n + 1` as a value |
| 3c | tuple fields |
| 3d | `let k : Nat := e` (`AscSpec`, an identity function for `Nat` next to `@`) |

## Tests per part, against Lean

`grid.py` with `NAT=1`, `fuzz_nat.py`, the attacks of NAT1, `terms_nat.py`, and the planted mistakes, moved into `numrule/run.sh`.
Loops with two or three `Nat`s and the counter at each place. One must-refuse text for each case of a, b and c.
For d: a `Nat` variable, `len'` and a call that returns a `Nat`, each into a `UInt64` field, in every way to build a structure, inside and outside a `let`. GATE-2 is asked to add a `Nat` variable to
its matrix (`type_place.py`, STRUCT=1).

## Largest risks

* Rule 3 changes how a loop is recognised for **every** loop. For programs without a second `Nat` the result must be the same: checked by comparing the machine code of all test programs before and after.
* The number rule describes Lean as tested, not as proved. A wrong type means a wrong value from step 4 on, not before, because step 3 has no arithmetic.

## With every part

A line in OWNER_REVIEW.md: which trusted definitions changed, how many lines, what a reviewer should look for. After 3a: the measured build time and code size.
