# Book survey 2 (SON-BOOK2): nano B2 vs the first survey

Compiler: `Testing/nano/v2self/B2.bin`, run as `qemu-riscv64 shim_rv B2.bin < prog` (shim built from `run/shim/shim_rv.c`; `qemu-user` had to be apt-installed here). A rejection = empty output (shim prints `status 1, 0 output bytes`). Accepted = code produced only; **nothing was executed**. The first survey's probe files were never committed (scratchpad only), so the probes are re-created from its table: `book_survey2/probes/` (35 one-feature probes) and `book_survey2/run.sh`. Each probe is one `def z` plus the entry `def m (x : List UInt8) : List UInt8 := put [] (z ...)`. **A program without `def m` is rejected** (a lone def gives empty output), so nothing from the book compiles verbatim for that reason alone.
The book source (fp-lean) is not in the repo or reachable offline: the 21 book functions in `book_survey2/book/` are retyped from memory of the first survey's list, not extracted. Treat as indicative.

## 1. Verbatim book programs: 0 of 21 (first survey: 0)
`book/*.lean`: add1, maximum, isZero, pred, double, triple, quadruple, timesTwelve, plus, times, even, halve, div, length, Pos.toNat-like, `n % 2 == 0`, `Int` abs, tuple swap, `Point` with `Float`, `head?`, `String.length`: all rejected. Every one has `Nat`/`Bool`/`Int`/`List α`/user types in its signature (nano: `UInt64` scalars, `Nat` as fuel only) and none has `def m`.

## 2. With the minimum rewrite (Nat -> UInt64 + an `m` entry): `book_u64/`
Accepted: add1, maximum (`if n < k`), double, triple, quadruple, timesTwelve (6/6 scalar rows), plus `div` as a fuel loop with `/`-free subtraction (`d : Nat → ...`, 996 B). The first survey estimated ~17 such scalar functions; the Nat->UInt64 rewrite works for exactly the ones that need only `+ - * <`/`==`/`if`.

## 3. Probe table: first survey -> now
| feature | survey 1 | now |
|---|---|---|
| `/`, `%` | no | **yes** |
| `^^^` | no (not a source token) | **yes** |
| non-tail self-call on fuel (`z n a + 1`) | no | **yes** |
| signed-compare idiom (xor 2^63 then `<`) | n/a | **yes** (912 B) |
| `match` on a scalar (`| 0 => .. | _ => ..`) | no | **yes** |
| `<<<`, `>>>`, let chains, trailing `--` comment | yes | yes |
| `>`, `>=`, `<=`, `!=` | no | no |
| `&&`, `\|\|`, `!` in conditions | no | no |
| `Nat` as parameter/result (not fuel) | no | no |
| `Bool` result, `UInt8/32`, `Int`, `String`, `Option`, `Array` | no | no |
| `fun`, tuple result, `structure`, `inductive`, `namespace`, `class`, `{α}` | no | no |
| non-fuel `match` on `Nat` (`0` / `n+1` as value) | no | no |
Counts: 13 of 35 probes accepted now (base, comment, `/`, `%`, `^^^`, shifts, let chain, `<`, `match` on scalar, tail fuel, non-tail fuel, fuel with `/ %`, signed idiom); 22 rejected. Survey 1 had 7 accepted of its 29 probes; the newly accepted features are `/`, `%`, `^^^`, non-tail fuel, `match` on a scalar (signed idiom is new in this list).

## 4. Re-ranked missing features (needed-by counts from survey 1's scan of 474 non-IO decls, not rescanned)
Front end = parse/elaborate/desugar only (no proof or back-end change if it lowers to existing nodes); back end = new IR/codegen/proofs.
| # | feature | needed by | unblocks alone | side | change vs survey 1 |
|---|---|---|---|---|---|
| 1 | structures / inductives / enums (+ `match` on them) | 300 | 31 | back end (tags, heap for recursive) ; scalar-only structure = front end flattening | same, now top |
| 2 | non-byte `List α` | 196 | 8 | back end (heap lists) or front end via `Buf` | same |
| 3 | polymorphism `α` | 191 | 3 | front end (monomorphise) | same |
| 4 | `String`/`Char` | 110 | 7 | front end if `String` = `List UInt8` | same |
| 5 | `Option`/`Except` | 101 | 3 | back end (tagged) after 1 | same |
| 6 | type classes | 94 | - | front end (static resolution) | same |
| 7 | closures / `fun` | 83 | 1 | back end | same |
| 8 | `Int` (signed) | 44 | 2 | **front end now**: `/`,`%`,xor idiom exist; needs `Int` typing + signed `/`,`%`, `>=` sugar | was back end; down to front end except signed div/mod |
| 9 | scalar sugar: `Nat`=`UInt64` params, `>`,`>=`,`<=`,`!=`, `&&`/`||`/`!`, `Bool` as 0/1 | ~17 scalar fns + all comparisons in other rows | ~17 | **front end only** | now the cheapest unblock (survey 1 #1 too, still not done) |
| 10 | recursion beyond fuel (structural on a value, 57) | 57 | 7 | back end | **partly done**: non-tail on fuel works; structural on `List`/ADT still needs 1/2 |
| 11 | `UInt8/16/32` | 3 | 3 | front end (mask) | same |
| - | `/`, `%`, `^^^`, non-tail fuel | - | - | - | **removed from the list (done)** |
Dropped from survey 1's "back end" list: `/`, `%`, non-tail fuel recursion. Still out of scope: dependent types (94), `Float` (6), `Array` (15, generic), monads (44, after 1/5/7).

## 5. Recommendation
1. Front end only, one change set: `Nat`-as-`UInt64` params/results, `>`, `>=`, `<=`, `!=`, `&&`, `||`, `!`, `Bool` as 0/1, `def m`-less entry. Turns the 6/6 `book_u64` rows into verbatim-shaped programs and removes the largest syntactic blocker across all rows.
2. Monomorphisation + static instance resolution (front end): 191 + 94 needers.
3. Scalar structures/enums flattened to slots, tuples (front end), then tagged enums/`Option` (back end).
4. Heap `List α` / recursive ADTs (back end); structural recursion rides on it.
Caveats: accept = front end + codegen produced bytes, not correctness; the needed-by numbers are survey 1's heuristic regex counts, not rerun; book snippets are retyped.
