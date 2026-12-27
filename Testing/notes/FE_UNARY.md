# FE_UNARY: prefix `-a`, `~~~a`; names `a.add b`, `UInt64.add a b`; `max`, `min`

Branch `keep_round1_feunary`, base `keep_round1_final-green` @ c20cb515. Front end only: one new pass on token words.
Specification: `Nano/Lexer/OpSpec.lean` (rules, Lean's precedences, what is rejected). Proof: `OpSound.lean`, `DsTok.lean`.

## What nano accepts now

| text | read as | why it is the same |
|---|---|---|
| `-E` | `( E * M )`, M = 2^64 - 1 | `OpSpec.neg_eq` |
| `~~~E` | `( E ^^^ M )` | `OpSpec.compl_eq` |
| `UInt64.add A B` | `( A + B )` | `rfl` |
| `a.add B` (a: a name) | `( a <<< 0 + B )` | `UInt64.shiftLeft_zero` |
| `a.shiftLeft B`, `a.shiftRight B` | `( a <<< B )`, `( a >>> B )` | `rfl` |
| `max P Q` (P, Q: one token each) | `( if P < Q then Q else P )` | `OpSpec.max_eq` |
| `min P Q` | `( if Q < P then Q else P )` | `OpSpec.min_eq` |

The names are `add sub mul div mod land lor xor shiftLeft shiftRight`. A new operator with a name is one row of
`OpSpec.methods`, one line of `C.t99`, and one line of `NAMES` in `op_probe.py`; the proofs go over the table.

## Numerals (the trap)

A rewrite must not give an operand a type it does not have in Lean, nor hide that it has none yet.
* M stands right of E in the same operator tree, so a tree of numerals stays one: Lean types it late, and so does NumSpec.
  Untyped `-5` is an `Int` in Lean (the default instance of `Neg`), not an error; nano rejects it (arithmetic on untyped
  numerals). `a + -5`, `-5 < a` are accepted.
* `a.add` is `UInt64.add` only when Lean knows a's type at the `.`: `let c := 5; c.sub 7` is `Nat.sub`, which is 0.
  NumSpec has that rule for the left operand of a shift, so the receiver is written `a <<< 0`. No other gate was found
  that needs no change of NumSpec.
* The operands of `max`, `min` stay untyped if they are: both are compared and returned, as in Lean.

## Rejected on purpose

* A numeral left of `a.add B` in the same operator tree (`3 + a.add b`, `a.add 1 + b.add 2`): NumSpec's rule for shifts.
  `a.add 1 + UInt64.add b 2` is accepted. The same rule rejects `~~~a + (b >>> 3)`. Lifting it needs a node kind of its
  own in NumSpec.
* A receiver in parentheses (`(a + b).add c`); an operator name without its arguments (`b |> UInt64.add a`).
* `max (a + 1) b`: the rewrite copies its operands. A helper def would avoid the copies, but it would have to be inserted
  into the user's program. Bind the operand with `let`. The kernel `natural/kadane_int.lean` needs this.
* In a program that uses `max P Q`, a `~~~`, a prefix `-` or a `.`: the names `max`, `min` for variables or definitions.
* An operand of a prefix operator that starts with `if`, `let` or `match`; negative literal patterns.
* `UInt64.sub 3 5` where nothing else gives the numerals a type; shifts of numerals (`UInt64.shiftLeft 1 a`), as `1 <<< a`.

## `a ^ n`: not done

A prototype (texts against Lean) found accepted programs that Lean rejects for a numeral base and for a name bound to a
numeral, so the base would have to be a name, written `a <<< 0 * a * ..`. That rejects the common uses `2 ^ 32` and
`3 * a ^ 2`. Not worth its size.

## Size

| step | C as RISC-V code (`B2.bin`) | C + x86 translator as x86 code (`self_X`) |
|---|---|---|
| base c20cb515 | 782,248 | 1,665,925 |
| prefix operators | 793,424 (+11.2 KB) | 1,687,030 (+21.1 KB) |
| names | 803,180 before the trim of `C.t95`, `C.l25` | 1,703,487 (+16.5 KB) |
| `max`, `min` | 806,984 | 1,712,594 (+9.1 KB) |

C has 449 defs (437 before). `Cert.all_ok` needs more heartbeats than Lean's default from about 440 defs on; `gen_cert.py` sets them.

## Tests

* `Testing/nano/v2self/fuzz/op_probe.py`: every form, every operator, wrong forms, names, layout, against Lean's `#eval`
  on 25 inputs: 814 texts, 427 accepted with Lean's output, 124 narrow, 263 rejected by both, no finding.
* `lit_probe.py`: 8 of the new literal operands in every context: 1010 texts, 366 accepted, no finding.
* `feat_fuzz.py`: features `uop` (prefix operators) and `nam` (names, `max`, `min`), also in `lit` and `mix`.
* `probe_count.sh`: 408 of 525 before and after (no probe of the set uses these forms), 0 violations, 0 miscompiles.
* The `terms` step of main_checks: lemmas and pairs of forms for every rewrite.

A user definition called `max` or `min` was accepted before this branch and is a strictness gap (Lean: ambiguous name).
`keep_round1_strictgaps` closes it (`NameData.lean`). After that merge, re-run `op_probe.py`: its rule on default events
may reject more programs that contain a `<<< 0` of a receiver.

## Gate

`ROOT=1 main_checks.sh` with defaults: all steps pass except `bridge` and `close_e2e`, which failed because
`bridge/lakefile.toml` did not list `Nano.Lexer.OpSpec`. After that one-line fix both were run again alone and pass (789 jobs;
16 of 16 fragments). Also run: `test_jx86.sh` (x86-64 fixpoint), the kernels, `terms.py full`. Skipped: `arm` (JointCloseDM),
`x86` (Kraken headline), `prelude_reexport` (no leanexport here), `fuzz_feat` (run by hand for `uop`, `nam`, `lit`, `mix`),
`probes` (run by hand), `nk_lean`. Clean Main build: 532 s, base 575 s.
