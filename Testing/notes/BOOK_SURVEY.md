# Book survey for nano (BOOK-SURVEY, 2026-12-01)

"The book" = *Functional Programming in Lean* (fp-lean, `examples/`, commit 0abeea5), the measuring stick of ROADMAP.md ("the book, lean-zip and lean-svg"). Older surveys of it (`BOOK_SURVEY3.md`, 359 pure functions) measured the **old frontx / RISC-V front ends**, not nano. This note re-reads them against **nano's front end** (self-compiled `Testing/nano/v2self/B2.bin`).

## What was run vs read
- **Run**: 29 one-feature probes (below) through `B2.bin` under `qemu-riscv64-static` + `shim_rv` (a rejection = empty code). Only whether the front end accepts a construct; no program was run.
- **Read / scanned**: a regex scan of all 474 non-IO `def`/`abbrev` blocks of `Examples/*.lean` (not `ExampleSupport`; `discarding` regions dropped) for features; crude (no elaboration), so counts are +-10%. Cross-checked by hand on the scalar-Nat set (agrees). Population differs from BOOK_SURVEY3's 359 (the scan keeps constants and helpers), so ranks, not totals, are comparable.
- Not done: no program was compiled verbatim (none can be: see A); no Lean toolchain here, so `semrun` was not used.

## Nano's accepted language today (probe results)
Accepted: `UInt64` scalar defs, `let x := e;`, `if a == b` / `if a < b`, `+ - *`, bit ops, calls to earlier defs, `List UInt8` input via `rd`/`len`, `put` output, `Buf`, tail-recursive fuel loops (`| 0, .. | n+1, ..`), and `--` comment lines (probe `comment` accepted).

| probe | accepted |
|---|---|
| `def z (n : UInt64) : UInt64 := n + 1`, long def names (`add1`), `let total := n+1; total`, `if a < 7 then 7 else a`, tail fuel loop | yes |
| `n : Nat` as parameter/result (book's `add1`) | **no** |
| `if a > 7`, `>=`, `<=`, `!=` | **no** (only `==`, `<`) |
| `/`, `%` | **no** |
| `&&` in condition (`a == 1 && a < 5`) | **no** |
| `Bool` result, `UInt32`, `Int`, `String`, `Option`, `Array`, `fun`, tuple result `UInt64 × UInt64` | **no** |
| `structure`, `inductive`, `namespace ... end`, `match` on a scalar | **no** |
| non-tail self call (`f n a + 1`) | **no** |

## A: compiles today verbatim: **0 programs**
Every book function uses `Nat`/`Bool`/`List α`/user types in its signature; nano takes only `UInt64`, `Buf`, `List UInt8`. The nearest, `add1 (n : Nat) : Nat := n + 1`, is rejected until `Nat` is read as `UInt64` (probe `add1_nat` vs `add1_u64`).

## B / C summary (scan population 474 non-IO decls; 47 IO decls skipped)

| chapter | decls | B0 front-end only | B1 scalar recursion (B if tail, else C) | C back-end |
|---|---|---|---|---|
| 1 Getting to Know Lean | 91 | 15 | 6 | 70 |
| 3 Props / indexing | 14 | 3 (all trivial, no value) | 0 | 11 |
| 4 Type classes | 56 | 0 | 0 | 56 |
| 5 Monads | 104 | 0 | 0 | 104 |
| 6 Functor/Applicative/Monad | 41 | 0 | 0 | 41 |
| 7 Monad transformers | 48 | 1 | 0 | 47 |
| 8 Dependent types (+ universes) | 75 | 2 (Nat.plusL/R) | 0 | 73 |
| 9 Programs, proofs, performance | 42 | 0 | 1 | 41 |
| other (cat, hello) | 3 | 1 | 0 | 2 |
| **total** | **474** | **22** (about 17 real) | **7** | **445** |

The real B set, by hand (Intro/Monads): `add1`, `maximum`, `isZero`, `pred`, `Nat.double`, `Double.double`, `triple`, `quadruple`, `timesTwelve`, `times3`, `Match.even`/`halve` shapes, `zeroX`. Changes needed (all front end): read `Nat` as `UInt64`, `match` on `0`/`n+1` -> `if`, `>`/`>=`/`<=`/`!=` desugared to `<`/`==`, `Bool` as 0/1 words. Of BOOK_SURVEY3's 85 frontx-compiled rows, roughly 17 are this scalar set (B), 8 scalar recursion (`plus`, `times`, `minus`, `halve`, `even`, `div`), about 27 `List Nat` views (`length`, `take`, `reverse`, TCO variants), about 22 user inductives (`Pos`, `BinTree`, `Weekday`), about 22 `Option`/`Except` chains: all of those after the first 17 are C for nano.

## Features ranked by programs that need them (scan, non-exclusive) and by programs they unblock alone

| # | feature | needed by | unblocks alone | class | nano note |
|---|---|---|---|---|---|
| 1 | user structures / inductives / enums | 300 | 31 | C (front end can flatten scalar-only structures/enums to slots if tuples exist; recursive ones need heap) | no `structure`/`inductive`/`match` now |
| 2 | `match` on data (patterns) | 201 | - | C with 1 | follows 1 and lists |
| 3 | non-byte `List α` (cons, pattern, result) | 196 | 8 | C (heap lists) or B via `Buf` rewrite | only input `List UInt8` read-only |
| 4 | polymorphism `α` | 191 | 3 | B (monomorphise at `UInt64` in the front end) | book instantiates a type once |
| 5 | `String` / `Char` | 110 | 7 | C-small if `String` = `List UInt8`, `Char` = scalar | |
| 6 | `Option` / `Except` / `Sum` | 101 | 3 | C after 1 (tagged value) | |
| 7 | type classes / instances | 94 | - | B if resolved statically (inline instance methods) | |
| 8 | dependent types / proofs | 94 | 1 | out of scope (erase proofs, `Fin` = scalar) | ch. 8 mostly types, nothing to run |
| 9 | closures / higher-order | 83 | 1 | C (defunctionalise or closure alloc) | |
| 10 | recursion beyond fuel loops (non-tail, structural on a value) | 57 | 7 | C (call stack or fuel from value) | spec says non-tail rejected |
| 11 | signed `Int` | 44 | 2 | C-small (signed `<`, `/`, `%`; add/sub/mul same bits) | Int64 dropped in v2 |
| 12 | monads / `do` | 44 | 1 | C after 1, 6, 9 | |
| 13 | `Array` | 15 | - | C (generic arrays; `Buf` is UInt64 only) | |
| 14 | `Float` | 6 | - | out of scope (no FP semantics) | |
| 15 | `UInt8/16/32` | 3 | 3 | C-small | |
| - | `/`, `%`, `<=`, `>=`, `>`, `!=`, `&&` | (scalar ops, in many) | - | `<=`, `>`, `>=`, `!=`: B (desugar); `/`, `%`: C-small (new op + proof) | probes above |

## Recommended order (cheapest unblocks first)
1. **Scalar sugar** (B): `Nat` = `UInt64`, `>`, `>=`, `<=`, `!=`, `&&`/`||`, `Bool` as 0/1, `match` on literals/`n+1`. Gets the ~17 Intro scalar functions; one front-end change set.
2. **Tuples / structures with scalar fields as multiple slots** (front end flattening, if the AST already has tuples in loop state; B). Unlocks `Point`-style code and the 31 "struct alone" programs.
3. **Monomorphisation + static instance resolution** (B): removes `α` and class blockers (191 + 94 needers) without back-end work.
4. **`/`, `%`, signed compare** (C-small): `Int` and the 23 Int-blocked rows; also lean-zip needs `/`.
5. **Enums / inductives with `match`** (C): tagged words, then recursive types on a heap; unblocks `Option`/`Except` (101) and the monad chapter.
6. **Non-tail recursion** (C, call stack) and **`List α` heap lists**: the TCO/List-view rows (about 27) and recursion (57).
7. **`String`/`Char`** as bytes (cheap once 5 exists), **closures**, then **Array**. Dependent types and `Float`: leave out.

Caveats: counts are heuristic (regex features, not elaboration); "B" means by reading, not tried; the nano subset may widen (NANO_V2_SPEC.md §1 says growth is by owner decision). Scan script is not committed (it lived in the scratchpad); rerun from this note's description.
