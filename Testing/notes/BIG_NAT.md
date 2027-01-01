# `Nat` beyond 64 bits: the plan
A plan only, nothing is built. **M** = measured, **P** = read off a definition or proof that exists, **E** = my estimate. Closes MUST_FIX_NAT_64BIT.md when done.

## Recommendation
**Way B: as Lean does it. A `Nat` stays one word while it is small, and becomes a block of digits in the work memory when it is not.** Not a fixed wider number.
1. Only B removes the condition `NoBig` and the stop -75. 128 or 256 bits only move the limit: both stay in the headline, and MUST_FIX_NAT_64BIT.md stays open.
2. Small numbers stay about as fast as now (below). With a fixed width every `Nat` pays, always.
3. The long operations are ordinary defs in nano's own language, put in front of a program that needs them, as `def @` is today. So they need **no proof about machine code**: only
   that the digits mean Lean's `a + b`, a theorem about lists. The proven compiler does the rest, on all three processors.

The price is one large proof in the middle: today a `Nat` is a word in every proof, then it is a word or a block. **The open point is not the arithmetic but who frees a big number** (below).

## What Lean does (P)
A `Nat` is one 64-bit word. Below 2^63 the word holds the number and a mark in its lowest bit; above, it is the address of an object with the digits and a count of its users. Each `+` tests the
marks and the carry and calls a C library (GMP) if one fails. The objects never change, so many names may share one; the count says when the last one is gone.

## The two ways
| | A: fixed, 128 or 256 bits | B: a word, or digits in memory |
|---|---|---|
| a value | 2 or 4 words in every variable, argument and result | 1 word, marked; big: the address of a block |
| limit | 2^128 or 2^256 | the work memory, and the longest list |
| `NoBig`, `UsesNat` in the headline | stay, with another number | **go** |
| status when it does not fit | -75, as now | -12 (memory), or the stop of a full list; **-75 goes** |
| small numbers | `+`: 2 or 4 additions with carry instead of 1; `*`: 128 bits need 3 multiplications and one high half; every copy, call and loop step moves 2 or 4 words (E) | test two marks, then as now (E: 3 to 5 instructions more for each operation) |
| `/`, `%` | a routine for every division, or a test "both small" in front | the same test; long division only for big numbers |
| memory, ownership | nothing changes: a `Nat` can be copied like a word | **new: blocks that must be freed** |
| proof | moderate: carries, a long division, wider values in the code generator | large: see below |
| is it used again later | no, B replaces it | yes: trees and `Int` need the same kind of value |

Today (M, RISC-V instructions for one step of a loop of 100,000): `c + 1` 14 on `UInt64`, 19 on `Nat`; `(c * 5 + 1) / 7` 23 and 36. So the test for 2^64 already costs 5 to 7 for each `+` or `*`; in B the
test of the marks takes its place in part.

**Why not A first, as a quick step?** It would touch the same places (values, code generator, the three processor proofs), and its division and carry proofs are for a fixed number of words. Only if one
program needs 128 bits soon and nothing larger, A is the shorter way.

## B, what changes
**`Spec/`: nothing (P).** `memoryNeeded` is the least memory with which the run does not run out; the digits count by themselves.

**The headline gets shorter (P):** the line `(UsesNat src = true → NoBig src input)` goes, and so does the -75 line in "how a run can end". What nano says a program means (`ExprSpec`) is already Lean's own `+` without a limit and does not change.
What remains of the limit: `memoryNeeded ≤ workLength`, and a number of more digits than the longest list falls under `NoCap`, which is proved for the three processors only as far as the lists are: **to check first**.

**The meaning (`Sem`), to be shown to the owner:** a value is a word, a list, or a `Nat` of any size; `+ - * / %` give Lean's result; the stop `big` goes. Numbers of 2^64 or more in a program's text are accepted (refused now, M).

**The digits.** 32 bits in each word of the block. Then a product of two digits plus carries fits in 64 bits, and long division needs only the 64-bit division that all three processors have. It wastes half the block, and can change later without any change in a statement.

**Division.** First the schoolbook method, digit by digit, with its usual guess for each digit; by a one-digit number (printing in base 10) a simple loop. Fast methods for very long numbers: not planned.
`x / 0 = 0` and `x % 0 = x` as now.

**Who frees.** nano frees a list at its last use, and a list that will be written has one owner. A `Nat` is used freely: `n + n`, `f n n`. Three ways:
| | for | against |
|---|---|---|
| 1. copy a big number when a second name needs it | the ownership rules for lists do the rest; a small number costs one test | copies: 1,000 uses of a long number are 1,000 copies |
| 2. count the users in the block, as Lean | no copies | a new kind of memory proof: who counts, in every rule |
| 3. never free until the def ends | simplest | a loop that runs long fills the memory |

I recommend 1, and 2 later if programs copy too much. Big numbers are never written in place, so a *lent* number needs no copy: `n + n` copies nothing.

## Order of work
| step | result | size of the proof |
|---|---|---|
| 1. the long operations as nano defs on digit lists, with their theorems in Lean | usable at once by hand in any program; tests against Lean at 2^64, 2^128, factorials | medium; division is half of it |
| 2. values of two kinds in `Sem`, ownership for them, one pass that turns `a + b` into "both small and no carry, else the long def" | the rule on paper, tested against Lean before any proof | – |
| 3. the proof of that pass | the largest part: a relation between "a `Nat`" and "a word or a block" through all stages | large |
| 4. the small case in the code generator (marks), three processors | as in step 4 of `Nat` now, the same places | as step 4 |
| 5. headline without `NoBig`, shown to the owner; `Int` on the same blocks (a sign beside the number) | MUST_FIX_NAT_64BIT.md closed | small |

Step 1 is worth doing alone: it changes nothing in the compiler, and it shows the real speed. **Before step 2:** lists and arrays that hold `Nat`s (refused now, M), because such a list would own the blocks of its numbers. A structure may have a `Nat`
field already; only an operator right behind it is refused (`p.r + 1`, FOR_TODAY.md).

## Questions for the owner
1. B, and not a fixed 128 bits first?
2. Copy a big number for a second owner (1), or count users as Lean does (2)?
3. How large, in practice? For a few hundred digits the schoolbook methods are enough; for a million they are not.
