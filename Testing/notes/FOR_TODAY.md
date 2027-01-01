# FOR.md against today's nano (2027-01-01)
Read and run against keep_round1_nat4, Lean 4.37, B2.bin 722,044 bytes. **M** measured, **E** estimate. FOR.md is on keep_round1_attacks.

## Still right
* `Loop.lean` builds on Lean 4.37, three standard axioms (M): `for` is the loop with fuel, exactly.
* The trial rules against Lean 4.37 (M): `trap` 19 programs and every 12th of `small`, 2,789 programs: 0 wrong. `rand` did not finish in 4 minutes beside the processor build: **not known on 4.37**.

## Out of date
| FOR.md says | today |
|---|---|
| `Nat` as a value is step 0, by others | `+ - * / %`, comparisons, parameters, results, tuples are there. Missing: `.toUInt64`, `.toNat`, `.size` (MEMORY-SHARE, step 3); `<<<`, `>>>` on `Nat` (nobody yet; lean-svg's `rev` and `alphabetBits` use them) |
| the later stages "stay as they are" | **wrong for the shape that the trial rules write.** Of 778 rewritten programs of `small` nano takes 32 (M, conversions replaced by a small def). Nearly all the rest is the shape, below |
| the state is a product, a `return` puts an `Option` in front | `Option` or `Bool` in a tuple is refused (M) |
| hidden names `%l0`, `%s`, `%i` | `%i` and `%l` are taken by the list stages; others to be chosen |
| first tests: Adler-32 and CRC-32 of lean-svg | Adler-32: the outer function has two nested `for` with `let mut` on `Nat`, but needs `ByteArray`, `.toNat`, `.toUInt64`, `Nat.min`, `q.1`. CRC-32 has no `for` at all: `foldl`, `UInt32`, `Array.ofFn` |

## The shape must change, then the later stages do stay as they are (each line M, one program each)
| refused today | accepted today, and what the new stage should write |
|---|---|
| a parameter in front of the colon: `def lp (x : UInt64) : Nat → ..` | behind the fuel, as an argument: `lp n x (i + 1) y` |
| `let (a, b, c) := ..`, three names | a hidden **structure** as the state; `Nat` and `Option` fields in it work |
| `(some e, x)` for an early `return` | the same structure with an `Option` field, or a flag and a value |
| `let y := if c then (let y := ..; y) else y` | with the type: `let y : UInt64 := if ..`; for several variables a hidden def for the branch |
| a loop that changes nothing gives `Unit` | leave it out |

A structure's fields count as words among the 250 names, as FOR.md says. Found beside it: an operator right behind a `Nat` field is refused (`p.r + 1`; `1 + p.r` and `let k : Nat := p.r; k + 1` work). Never a wrong
value. One condition in `TypSpec.oper`, `s0.c = 1`; it belongs to step 1, because the state will have `Nat` fields.

## Order
1. The trial rules write the new shape; `loops.py` also asks nano, not only Lean. Nothing is built before `small`, `trap` and `rand` are through both.
2. FOR.md's step 1 (`Id.run do`, `let mut`, `x := e`, `if` without `else`) with the repair for `Nat` fields, **and** step 2 (`for i in [a:b]`) in one go: step 1 alone runs nearly no program of ours.
3. `break` and `continue`, then `return`: together 549 of svg's 740 loops.
4. `for x in v` when MEMORY-SHARE's arrays are in.

**First tests:** `bitLength` of lean-svg (Geom.lean, a loop of 64 rounds, two `let mut` on `Nat`, an `if` without `else`; no arrays). Rewritten by hand into the new shape nano compiles it today, and it gives Lean's kind of answer
for 0, 7, 2^56 and 255 * 2^56 + 1: 0, 3, 57, 64 (M). Then `rev` and `alphabetBits` (need shifts on `Nat`), then Adler-32 after the arrays.

## Bytes and hours (E)
* **Bytes: 30 to 45 KB.** Three earlier stages of this kind, measured when they were merged: `fun` and equations 22 KB, prefix operators 21 KB, `match` on the counter 13 KB. Then about 760 KB, warning line 900,000.
* **Proof: about 8,000 lines.** FOR.md says 4,000; for the lists the same kind of estimate was 1,200 and it became 2,393.
* **Hours: about 30 for all steps, 12 to 15 to the end of 2,** and about 4 more for each time all three processors are built. From the `fun` stage: 1,344 lines, 5 hours from its first commit to the merge. It was easier than this one.
