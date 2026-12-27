# NAT1: `Nat` in nano, milestone 1 (rules only)

Branch `keep_round1_nat1`, 2026-12-27, Lean 4.35.0-rc3. A prototype beside the compiler, in `Testing/natnative/nat1/`. Nothing in nano uses it, nothing is proved. Only `Nat` and `UInt64`, no `Int`.
Design: `NAT_NATIVE.md` on `keep_round1_natnative`. Numbers that do not fit in 64 bits stop the run (`MUST_FIX_NAT_64BIT.md`, still open).

## Result

* **No wrong value and no wrong accept** in 20,000 fresh random programs, 99 attacks, 47,040 grid programs and 50 natural ones.
* **Ten programs written by someone else: 0 of 10 accepted as written**, 8 after respelling, 2 impossible (next section but one). This is the more honest number.
* **The type rules refuse none of the 45 natural programs that nano's grammar can express after respelling.** Yet only **19 of 50 are accepted as written**: spelling and recursion are the problem, not types.
* The design holds. The next gain is in the grammar: six small spellings bring 19 to 42.

## The rule

The number rule of today with one more operand type. `Nat` may be a parameter, a result, a `let`, a tuple field, and the `n` of `| n + 1`.
`+ - * / %`, `==` and the order work on both types; shifts and bit operators only on `UInt64`; the two types never mix. A number that nothing decides is a `Nat`, at once.
`NatPass.lean` (321 lines with the comments) gives the tree for `Sem` with checked operators, and the Lean term. Parser: 14 lines changed or removed and 12 new, of 325 in `ParSpec.lean`; the code and proofs of the parser are not touched yet.

## Tests against Lean

| test | programs | Lean accepts | prototype accepts | wrong accepts | wrong values |
|---|--:|--:|--:|--:|--:|
| dense, seed 21 | 10,000 | 9,221 | 7,895 | 0 | 0 |
| order, seed 22 | 10,000 | 8,876 | 4,240 | 0 | 0 |
| attacks by hand | 99 | 89 | 68 | 0 | 0 |
| `grid.py` over `Nat` (verdicts only) | 47,040 | 44,994 | 33,664 | 0 | |
| `grid.py` over `UInt64` (verdicts only) | 56,644 | 53,826 | 40,222 | 0 | |

About 480 of the accepted programs in each random run stop on some input, because a number leaves 64 bits. Six inputs per program.

**Two mistakes were found on the way, both repaired:**
* `let v : Nat := match n / 0 with …; if 1 < v …`: Lean rejects it, the prototype and **also the real compiler** (with `UInt64`) accepted it. Now rule 6 of `NUM_RULE.md`.
* `(n ^^^ M) < (k ^^^ M)`, the form the desugaring gives to `>`, was read as `k < n` if the text itself holds it. The prototype refuses such a text. In the compiler, the desugaring should write a mark of its own for `>`.

**Lean's own terms** (`terms_nat.py`): of 2,000 random programs, 1,210 are accepted and compared: 10,981 defs, 10,407 the same term, 574 proved equal by Lean's kernel, 0 different.
The 45 natural programs and the 68 accepted attacks, in the version before the last repair: 0 different. Self-test, one change in each of 1,132 programs: 686 reported, 446 proved equal in spite of
the change (often it is in a `let` that is never used), 0 missed.

**Planted mistakes** (`plant.sh`): all 7 found. The weakest signal is `mul_wraps`, with 4 wrong values.

## Natural programs

23 from the book *Functional Programming in Lean* (of the 29 in FEATURE_BLOCKERS that need only `Nat`, five also need enums and one is a proof), 27 written by me. **Caveat:** I also wrote the rules, so my 27 lean towards what works, as the ten programs below show.

As written: 19 of 50 (6 of 23 book, 13 of 27 own). Why the 31 others are refused, in the order that wins most:

| to be accepted next | total then |
|---|--:|
| the counter of a loop need not be the first argument | 23 |
| `match n with \| 0 => … \| n + 1 => …` | 28 |
| names with a dot (`Nat.double`) | 33 |
| `Bool` results and `true`, `false` | 36 |
| `if a = b` | 38 |
| `≤` | 41 |
| definitions by cases without `fun` on several arguments | 42 |
| `let rec`, no result type, `n.toNat` | 45 |

The last 5 need recursion that nano's loop cannot do: `gcd` (well-founded), `fib` and `halve` twice (`n + 2`), `ackermann` (nested). `gcd` with a fuel argument is accepted.

### Ten programs by the coordinating session (`natural/ten.txt`, `ten_respelled.txt`)

Written before their author read the rules, and not adapted. Accepted as written: **0 of 10**. After a respelling that keeps the algorithm: 8 of 10, 0 wrong values.

| program | why refused as written | respelled |
|---|---|---|
| isqrt | `≤` | accepted |
| collatzLen | `≤`, `if … = …` | accepted |
| digitSum | `match fuel with`, `=` | accepted |
| powMod | `match e with` on the second parameter | accepted, `e` first |
| isPrime | `Bool` results, `≥` | accepted, 0 and 1 for `Bool` |
| score | `≤`; `max lo (a - b)`: `max` takes only names and numbers | accepted |
| daysInMonth | `Bool` result of `leap` | accepted |
| change | `if … = …` | accepted |
| isTriangle | `List.range`, a function as argument | impossible: needs lists and closures |
| sumTo | `for … in`, `mut` | impossible: needs `do` notation |

The type rules refuse none of the 8. `=`, `≤` and `≥` alone would give isqrt, collatzLen and change; `Bool` two more; the loop spelling two more; `max` of an expression one.

## `| n + 1 => …` with `n` used as a value

8 of the 45 need it (sumTo, sumToAcc, factorial, factHelper, countPrimes, isqrt, choose, triangleRow). In the prototype it is one clause of the parser. The code generator already reads the counter for the
recursive call. The proofs are not tried; my guess is 200 to 400 lines. I recommend it.

## The three reasons to abandon the design

| reason | now |
|---|---|
| one program over `UInt64` and `Nat` with a value different from Lean's | none found |
| the local rule loses more than a few percent of natural programs | 0 of 45, with the caveat above; of random dense programs it loses 14 % |
| the parser change is not small | small in the specification; code and proofs open |

## Limits

* `>` on `Nat` works only through the mark of the prototype.
* The memory and speed of checked operators are not measured here.
* The five questions for the owner in `NAT_NATIVE.md` are open. For question 5 (`let k : UInt64 := 3` instead of `let k := 3`) this milestone gives the number: no natural program needed it.

Run: `build.sh DIR` prints the checker; `natural.py`, `fuzz_nat.py`, `terms_nat.py`, `plant.sh` say how in their first lines. The grid is `Testing/nano/v2self/numrule/grid.py` with `NAT=1` (`keep_round1_numfix2`).
