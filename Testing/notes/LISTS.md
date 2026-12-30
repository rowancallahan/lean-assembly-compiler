# Lists as Lean writes them: plan (nothing is built yet)

Branch `keep_round1_lists`, base 3ead5591. **M** = measured by hand-written lowering through `B2.bin`, **E** = estimate.

## The idea
The rest `t` of a list is no value. While compiling, it is three words: **how many are left (a `Nat`), the list, the index.** So nothing new exists when the program runs.

| the user writes | the parser gets |
|---|---|
| `def s : List UInt8 → UInt64 \| [] => Z \| b :: t => S` | `def s : Nat → List UInt8 → UInt64 → UInt64 \| 0, x, i => Z \| n + 1, x, i => S` |
| `b.toUInt64` in S | `rd x i` |
| `s t`, `g t` (g another such def) in S | `s n x (i + 1)`, `g n x (i + 1)` |
| `s x` elsewhere | `s (len' x) x 0` |

The count is exact, so the loop has one test: 39 instructions per byte, 51 for the index loop with `if i < len x` that users write today (M). `s` and a `rev` give Lean's bytes, and so does passing `n` on to another def (M, one input).

## Order
1. **Reading (smallest useful step).** One list parameter, taken apart by equations or by `match x with` as the whole body, arms in either order, any other parameters; `b` only as `b.toUInt64`; `t` only as the list argument of such a def; from outside only a named list. With `put` in an accumulator this already writes `upper`, `rot13`, `cksum`, `wc -c`.
2. **Building.** `e :: r`, `r ++ q`, `[]` as a result. The def gets one more parameter, the output so far: `e :: r` is `put o e` and then `r`; `f t ++ [b]` is `put (f .. o) b`. Every list is written once, in linear time, never copied to put something in front.
3. **`UInt8` as a type** (`b == 10`, `\| 10 :: t`, `def up (b : UInt8) : UInt8`). Idea: a row of the types stage, as an enum, so that `b + 1` cannot be taken for a `UInt64`. Not examined in detail.
4. `x.map f`, `x.filter p`, `x.foldl f a` with a named def: one loop written per use. Needs 3.
5. `match t with` inside a body, `a :: b :: t`, two lists at once.

## Where
* A new stage `LstSpec.lean` (rules), `Lst.lean` (code), `LstSound.lean`, between `OpSpec.ops` and `FunSpec.fnDs`. After it the text has only fuel loops.
* Shared files, a line or a few each: `Lex2Spec` (`::` is 86, `++` is 87; today `b :: t` is lexed as two `:`), `Lex2.lean`, `DsSpec.dsM` and the `t..` that runs it, `Dsg.lean`, `DsTok`, the README's number table (I take t360 to t399). **OPTION: please leave 86, 87 and t360 to t399 free.**
* `Spec/`, the headlines, parser, number rule, ownership, freeing and back ends stay. Not checked yet: the layout rules (`LaySpec`) on `[]` and `::` in patterns.
* **Trust:** as with structures, the theorems speak about nano's term, which is the loop. New rules are trusted text. I add one theorem, once for all Z and S: the loop from `(len' x) x 0` equals the recursion on the list, for lists shorter than 2^64. That Lean reads the text so is tested, not proved.

## Ownership and freeing
A view never outlives its list: every use of `t` names the list itself, so the last use of a view is a use of the list, and the stage frees it after that. A view cannot be stored, returned or put in a field; in step 2 returning `t` copies its bytes into the output.
A built list read twice and then dropped works today in this form (M, one program). As now, a def's first `List UInt8` is the input and a built list is written `Bytes`; a def used for both is written twice.

## What must be refused (Lean's answer tried for most)
* `b + a`, `b + 1` used as a `UInt64`; in step 3 `b == 266` is `b == 10` in Lean.
* `s x`, `s (b :: t)`, `s2 x' t` with `t` at another list's place: no structural recursion. A missing or a second `[]` arm; `b :: b`.
* A name in the arm that hides `t`, `x` or the def; the whole `x` inside its own `match` (Lean accepts it); `rd t k`: `i + k` may wrap round 2^64 where Lean gives 0.

## What stays out
Lists of anything but bytes, `fun` as an argument, `reverse`, `drop`, `take`, views in structures, recursion that Lean proves by a measure.
**This does not reach all of the 33 tools:** 26 of 46 tool files have loops up to an end `e` before the end of the list (M, by text search). A view that starts anywhere and ends at the end does not replace those; pieces need `take` or a view with an end.

## Cost
| | |
|---|---|
| bytes | step 1 about 20 KB (E: the counter stage, the most similar, is 6.0 KB of source, and nano makes 2.6 bytes from one); steps 1 to 5 about 70 KB (E), so about 825,000 without OPTION's part. Warning at 900,000 |
| compile time | one scan for `::` in a text without lists, below 0.5 % (E); step 1 is dropped or changed above 3 % |
| proof | step 1 about 1,200 lines (E: counter stage 990) |
| work memory | `b.toUInt64 + s t` keeps 64 bytes per byte of input: 65 MB for 1 MiB. In the accumulator form 17 MB, all of it the output (M) |

## Tests, from the first day
Generator against Lean: two thirds hostile, one third ordinary. Counted each time: wrong accepts, wrong values, refused though valid, out of memory, compiled without frees (must be 0). Planted mistakes: index off by one, count not passed on, arms exchanged, `b` taken as a `UInt64`, a hidden `t`.
First the rules in Lean and the generator on them; size of the code before any proof; then the proofs.
