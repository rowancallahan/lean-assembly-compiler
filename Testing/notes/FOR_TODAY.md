# FOR.md against today's nano (2027-01-01)
Read and run against keep_round1_nat4, Lean 4.37, B2.bin 722,044 bytes. **M** measured, **E** estimate. FOR.md is on keep_round1_attacks.

## Loops are done only when both hold (agreed with the coordinator, 2027-01-01)
1. **The step `terms` covers programs with structures**, the hidden ones of loops too. Structures are accepted today and `terms` leaves them out, so this comes first, without loops, with a planted wrong term that it must notice. **Done for structures, and for `+ - * / %` on `Nat`** (the tool reads nano's own operators and gives Lean's exact value; the theorem has the condition `UsesNat src = true → NoBig src input`). `UInt8` is not covered (TERM_CHECK.md).
2. **The theorem for a program is about the text with `for`**, as the user wrote it, not about nano's rewritten one.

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

**The trial rules write this shape now** (Testing/nano/loops/DoTrial.lean, 2027-01-01). Lean 4.37, all numbers M:

| set | Lean takes | the rules take | wrong | nano's term of the rewritten text proved (proof tool) | proved equal to the program with `for`, for ALL inputs |
|---|--:|--:|--:|--:|--:|
| `trap` | 19 | 16 | 0 | 16 of 16 | 16 of 16 |
| `small`, every 4th | 4,670 | 2,003 | 0 | **2,003 of 2,003** (old shape: 32 of 778 accepted) | every 40th and every 29th: **478 of 478** |
| `rand`, every 100th | 366 | 333 | 0 | every 40th: 334 of 334 | every 100th and every 83rd: **527 of 527**; 202 with `for x in array` left out |

* **The proof that the two programs are equal is automatic:** tactic `loops_eq` (LoopsEq.lean), `loops.py` with PROVE=1. About 0.4 s a program, at most 23 s seen.
  The first version left 4 of 234 random programs open. **The tactic was too weak, the two sides did not differ:** 840 runs of each of the 4 (n = 0 to 13, 15 values, 4 arrays), 0 different, and all 4 are proved now. The reasons: it went
  back and tried everything again after a failure (3 ran out of time); it lost a decision made about a loop's result; and it paired a loop with the hidden def of another branch. The samples every 29th and 83rd were not looked at while it was repaired.
* **Condition of the stage:** every program of `small`, `trap` and `rand` that the rules take has this proof, and nano's term has the proof tool's.
* **What the rules refuse** is nearly all statements behind a `break`, `continue` or `return`, which never run. In the stage `why` must name the line: "nothing may stand behind `break`".
* **nano has no `.toUInt64`, no arrays yet:** the first is a small def in these tests, programs with arrays are left out (298 of `rand`).
* More rules found on the way: `⟨x, n + 1⟩` and `l (5 - 1) ..` are refused, a name in front works (`let k : Nat := n + 1; ⟨x, k⟩`); `Option (UInt64)` with brackets is refused, `Option UInt64` works.

## Is the term still the one that Lean makes of `for`?
**No, and it would not be with a tuple either:** Lean's term has `forIn` in it, nano's a hidden def with fuel. What must hold is that the two are EQUAL, and that is shown in Lean:
* **For every loop, once (P):** `hidden_loop` in Testing/nano/loops/HiddenLoop.lean: a def that does in each round what Lean's body does is Lean's loop, whatever it returns, tuple or structure. With `for_range` that is Lean's `for`.
* **For two whole programs, by hand (P):** `bitLength` and a search with an early `return` (an `Option` field): nano's version with a hidden structure equals the program with `for`, for all inputs. Three standard axioms.

**What the main theorem says and does not say.** `nano_theorem` speaks of the term nano makes (`emitXs`), here as for `match` or structures today. That this term is Lean's is shown beside it, in two ways, and both need work for loops:
| check | today | for loops |
|---|---|---|
| step `terms`: Lean's kernel compares the two terms of every test program | since 2027-01-01 it gives programs with structures to the proof tool (`terms_struct.py`): 66 proved, 7 of 7 planted mistakes noticed (M) | must take a hidden structure, with a small proof per loop through `hidden_loop` |
| the proof tool: a certificate for one program of the user | does not know `for` | the same small proof |

Until both can do it, loops have only tests by value. I would not call them done before `terms` covers them.

## Order
1. The trial rules write the new shape; `loops.py` also asks nano (NANO=1) and proves the two programs equal (PROVE=1). **Done for the samples above;** the full sets are to be run once before the stage is built.
2. FOR.md's step 1 (`Id.run do`, `let mut`, `x := e`, `if` without `else`) with the repair for `Nat` fields, **and** step 2 (`for i in [a:b]`) in one go: step 1 alone runs nearly no program of ours.
3. `break` and `continue`, then `return`: together 549 of svg's 740 loops.
4. `for x in v` when MEMORY-SHARE's arrays are in.

**First tests:** `bitLength` of lean-svg (Geom.lean, a loop of 64 rounds, two `let mut` on `Nat`, an `if` without `else`; no arrays). Rewritten by hand into the new shape nano compiles it today, and it gives Lean's kind of answer
for 0, 7, 2^56 and 255 * 2^56 + 1: 0, 3, 57, 64 (M). Then `rev` and `alphabetBits` (need shifts on `Nat`), then Adler-32 after the arrays.

## Bytes and hours (E)
* **Bytes: 30 to 45 KB.** Three earlier stages of this kind, measured when they were merged: `fun` and equations 22 KB, prefix operators 21 KB, `match` on the counter 13 KB. Then about 760 KB, warning line 900,000.
* **Proof: about 8,000 lines.** FOR.md says 4,000; for the lists the same kind of estimate was 1,200 and it became 2,393.
* **Hours: about 30 for all steps, 12 to 15 to the end of 2,** and about 4 more for each time all three processors are built. From the `fun` stage: 1,344 lines, 5 hours from its first commit to the merge. It was easier than this one.
