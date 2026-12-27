# FE_UNARY: prefix `-a`, `~~~a`; names `UInt64.add a b`; `max`, `min`

Branch `keep_round1_feunary`, on top of `keep_round1_strictgaps` @ c089c6ec (which has d1). Front end only: one new pass on token words.
Specification: `Nano/Lexer/OpSpec.lean` (rules, Lean's precedences, what is rejected). Proof: `OpSound.lean`, `DsTok.lean`.

## What nano accepts now

| text | read as | why it is the same |
|---|---|---|
| `-E` | `( E * M )`, M = 2^64 - 1 | `OpSpec.neg_eq` |
| `~~~E` | `( E ^^^ M )` | `OpSpec.compl_eq` |
| `UInt64.add A B` | `( A + B )` | `rfl` |
| `max P Q` (P, Q: one token each) | `( if P < Q then Q else P )` | `OpSpec.max_eq` |
| `min P Q` | `( if Q < P then Q else P )` | `OpSpec.min_eq` |

The names are `add sub mul div mod land lor xor shiftLeft shiftRight`. A new operator with a name is one row of
`OpSpec.methods`, one line of `C.t99`, and one line of `NAMES` in `op_probe.py`; the proofs go over the table.

## Numerals (the trap)

A rewrite must not give an operand a type it does not have in Lean, nor hide that it has none yet.
* M stands right of E in the same operator tree, so a tree of numerals stays one: Lean types it late, and so does NumSpec.
  Untyped `-5` is an `Int` in Lean (the default instance of `Neg`), not an error; nano rejects it (arithmetic on untyped
  numerals). `a + -5`, `-5 < a` are accepted.
* The operands of `max`, `min` stay untyped if they are: both are compared and returned, as in Lean.

## The dot form `a.add b`: built, proved, taken out

Lean reads `a.add` as `UInt64.add` only when it knows a's type at the `.`: `let c := 5; c.sub 7` is `Nat.sub`, which is 0. The
rewrite must therefore ask for a type at that place. The only form that did it was `( a <<< 0 + B )`: NumSpec wants a type
for the left operand of a shift. But NumSpec also counts a shift as a default event (STRICT_GAPS.md), and Lean has none
there. So `let k := 7; a.add b + k` was rejected: 6 of 15 ordinary programs with `a.op b` that were tried; none of them
was lost with `UInt64.op a b`. `a.add b` is the first customer of a real type mark: a mark without a run-time cost (planned for `let x : UInt64 := E` on
keep_round1_ascribe) would bring it back: one more case in `OpSpec.named` (cell 3, "last argument awaited"), and the code
in the history of `C.t95` (commit cca0045e).

## Rejected on purpose

* `a.add b`, and every other use of `.` than `UInt64.op`; an operator name without its two arguments (`b |> UInt64.add a`).
* `~~~a + (b >>> 3)`: the numeral M stands left of a shift.
* `max (a + 1) b`: the rewrite copies its operands. A helper def would avoid the copies, but it would have to be inserted
  into the user's program. Bind the operand with `let`. The kernel `natural/kadane_int.lean` needs this.
* In a program that uses `max P Q`, a `~~~`, a prefix `-` or a `UInt64.op`: the names `max`, `min` for variables or definitions.
* An operand of a prefix operator that starts with `if`, `let` or `match`; negative literal patterns.
* `UInt64.sub 3 5` where nothing else gives the numerals a type; shifts of numerals (`UInt64.shiftLeft 1 a`), as `1 <<< a`.

## `a ^ n`: not done

A prototype (texts against Lean) found accepted programs that Lean rejects for a numeral base and for a name bound to a
numeral, so the base would have to be a name with a mark of its type (as for `a.add b`). With `a <<< 0` that rejects the common uses `2 ^ 32` and
`3 * a ^ 2`. Not worth its size.

## Size

| | C as RISC-V code (`B2.bin`) | C + x86 translator as x86 code (`self_X`) |
|---|---|---|
| strictgaps c089c6ec | 769,532 | 1,618,123 |
| this branch | 790,544 (+21.0 KB) | 1,657,729 (+39.6 KB) |

Measured before the merge, on c20cb515, for `self_X`: prefix operators +21.1 KB, names +16.5 KB (with the dot form), `max`,
`min` +9.1 KB. C has 485 defs (472 on strictgaps).

## Tests

* `Testing/nano/v2self/fuzz/op_probe.py`: every form, every operator, wrong forms, names, layout, against Lean's `#eval`
  on 25 inputs: 888 texts, 405 accepted with Lean's output, 200 narrow, 283 rejected by both, no finding.
* `lit_probe.py`: 8 of the new literal operands in every context: 1010 texts, 363 accepted, no finding.
* `feat_fuzz.py`: features `uop` (prefix operators) and `nam` (`UInt64.add a b`, `max`, `min`), also in `lit` and `mix`.
* `probe_count.sh`: 408 of 525 before and after (no probe of the set uses these forms), 0 violations, 0 miscompiles.
* The `terms` step of main_checks: lemmas and pairs of forms for every rewrite.

A definition called `max` or `min` is rejected by strictgaps' def-name check (NameSpec).

## Gate

On the merge with strictgaps c089c6ec (c5621db7): `ROOT=1 main_checks.sh` with defaults: no FAIL.
Skipped: `arm`, `x86`, `prelude_reexport`, `nk_lean`; `fuzz_feat`, `probes`, `kernels` were run by hand and pass.
