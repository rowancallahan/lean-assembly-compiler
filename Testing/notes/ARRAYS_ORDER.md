# Arrays: order, rules, size, time
A plan, no code yet. On top of keep_round1_nat4 (1f1d996fc) with the block layout. Details: ARRAYS.md. **M** measured, **E** my estimate. Hours are working time of one session, without waiting for a gate.

**Goal:** `rowStart` and `bandCellsJ` of lean-align, 51 lines, compiled with no line changed. Then Adler-32 and CRC-32 of lean-svg; both also need `for`, which is not part of this.

## Order
| | step | bytes (E) | hours (E) |
|---|---|--:|--:|
| 0 | the trial rules moved onto today's nano, and the whole test on them: planted mistakes for arrays (written, never run), `_` in every place where a name or a value may stand, older programs | 0 | 4 |
| 1 | small forms (`let (a, b, c) := ..`, `let c := a < b`, `@&`, parameters in front of the `:` with equations, `min k (max a b)`), and `Bool`, enums and structures in a tuple | 10,000 | 14 |
| 2 | `UInt32` | 4,000 | 8 |
| 3 | `i.toNat`, `a.size` as a `Nat`, a `Nat` as an index | 2,000 | 8 |
| 4 | `Array` of `UInt64`, `UInt32`, `UInt8`, and `ByteArray`. **`bandCellsJ` runs** | 10,000 | 18 |
| 5 | a copy where a program keeps the old array | 4,000 | 12 |
| 6 | constant tables, `extract`, `++` | 6,000 | 10 |
| 7 | arrays of structures | 8,000 | 20 |

* **Size:** B2 has 722,044 bytes (M), so about 748,000 after step 4 and 766,000 after step 7. Warning at 900,000, limit 1,048,576. Size is no obstacle.
* **Time:** about 52 hours to `bandCellsJ`. The estimates may be 50 % off: for comparison, `UInt8` took 13,228 bytes (M) and about a day from the rules to the first processor builds.
* **Two deliveries, not seven:** 1 and 2 together, then 3 and 4. Each needs the three processors built once (3 to 4 hours of machine time) and a gate.
* **`for`** should start while I do step 4. Otherwise Adler-32 and CRC-32 wait for it.

## The index, thought through anew
`Nat` is a value now: one word, and the program stops with -75 when a sum or a product reaches 2^64.
* **So `a[i + 1]!`, `a[a.size - 1]!` and `a[i * w + k]!` with `Nat`s are simply allowed.** Nothing wraps round. The older plan (hold the sum at the largest word) is dropped.
* **But the sentence for Lean must read at the `Nat` itself.** If it said "turn the index into a word, then read", it would be wrong from 2^64 on: Lean gives 0 there, the word form an element near the start. So the Lean term gets a read with a `Nat` index, the list's own `getD`. It is then true at every size, also when larger `Nat`s come.
* `a[(j + 1).toNat]!` with a `UInt32` or `UInt64` `j` stays as it is: the sum wraps first, in Lean too. `bandCellsJ` does only this, adds no `Nat`s, and so gets its theorem without the condition on 2^64.
* **You will see a change here:** the list of operations whose meaning stands under the main theorem (`prim` in `Nano/Expr/Eval.lean`) gets about three lines: word to `Nat`, size as a `Nat`, read at a `Nat`. It is not in `Spec/`, but its pin changes. Old and new text come to you first.

## New rules, in plain words
1. An array is a type of its own. `Array UInt64`, `Array UInt32`, `Array UInt8`, `ByteArray` and `Buf` are never taken for one another, as in Lean.
2. `a[i]!`, `a.getD i 0` and `b.get! i` outside the array give 0. `a.set! i v` outside changes nothing. Lean also prints a message there, nano does not.
3. `a[i]` without `!` is refused: Lean wants a proof, and nano does not check it yet. An index that is a word without `.toNat` is refused, as in Lean.
4. `UInt32` calculates modulo 2^32, shift amounts modulo 32. No mixing with other types without a conversion.
5. `#[]` needs a type that is written down.
6. Until step 5, a program that uses an array after giving it away is refused. After it, the array is copied there, and `why` names the line.
7. `let c := a < b` may stand only in `if c then`, `c && ..`, `c || ..` and `!c`. Lean allows more; the rest is refused.

## What to know before saying yes
* **The theorem speaks of lists.** For a program with `Array`, nano's sentence says `List UInt64`; for an element type `UInt32`, numbers below 2^32. That this is the same as your program rests on rules and tests, not on the main theorem, until the proof tool gives the missing step per program. `UInt8` has this gap already. The lemmas for single array operations are proved; for a whole program nothing is.
* **A wrong rule here gives a wrong value.** The trials had 0 wrong in about 7,000 programs (M). But the planted mistakes for arrays never ran, and another feature's trial rules took `_` where Lean refuses it. Hence step 0 before any code.
* **8 bytes for each element**, also in a `ByteArray`. A 1 MB array takes 8 MB. Packed bytes stay out, as decided.
* **The largest risk in time is step 5:** the copy needs a theorem of its own, that the program with copies means the same as without.
