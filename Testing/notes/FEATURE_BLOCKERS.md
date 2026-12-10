# FEATURE_BLOCKERS: language features that block real Lean programs from compiling with nano

Running list, started 2026-12-05 from green `keep_round1_final-green` @ 0d0a153. Probes (book programs, lean-align kernels) are evidence only; we are not porting them.
Counts are heuristic (regex scans, one-feature probes) and the sources use different units; every number says which. **Guess** = my estimate, not measured.

## What nano supports today
`UInt64` scalars (`+ - * &&& ||| <<< >>> ^^^ / %`, shifts by a numeral only), conditions `==` and `<` in `if`, `let x := e;`, `match` on a scalar literal (`| 0 => .. | _ => ..`), tail and non-tail self-recursion on a `Nat` fuel (G5), calls to earlier defs, `List UInt8` input and output, `Buf` (word array); prelude `rd len len' put bnew bsize bget bset bpush`; entry `def m (x : List UInt8) : List UInt8`, ≤511 defs, ≤16,384 parser nodes, input ≤2^20 bytes. No user types, no `Nat`/`Bool`/`Int` outside fuel slots, no classes, no `fun`. (Sources: BOOK_SURVEY_2 probe table, NANO_NARROWER, green README, memory-design §1.) The older BOOK_SURVEY said `/ %` and non-tail fuel were rejected; BOOK_SURVEY_2 re-ran them and they are accepted.
Result so far: 13 of 35 one-feature book probes compile (BOOK_SURVEY_2); 0 of 21 verbatim book functions (every one has `Nat`/`Bool`/`List α`/user types in its signature, or lacks `def m`).

## Blockers
Category: **FE** front end only (lexer/desugar/parser + proofs, no new codegen) · **CG** needs codegen/Sem · **MEM** needs the memory design (MEMORY_DESIGN.md, owner decisions pending) · **SPEC** needs a Spec/ change (owner). Size S/M/L is a guess from file layout.
"Needed by" = programs that use the feature, "alone" = programs it frees with nothing else added; both from BOOK_SURVEY (474 non-IO book decls) unless marked. "NN-n" = NANO_NARROWER probes rejected (432 probes).

| # | feature | evidence (count, examples) | cat. | size | depends on | status |
|---|---|---|---|---|---|---|
| 1 | structures / records (+ projection, `⟨a,b⟩` match) | needed by 300, alone 31 (book, with inductives); lean-align: 50 structures part 1, 85 part 2 (`PGen`, `GW` 16 fields, `TierOut`) | CG (+ bridge: emitted stream must carry `inductive` decls; MEMORY_DESIGN §2 calls it the largest new bridge piece) | L | tuples as surface syntax; non-recursive ones are unboxed slots, no heap | open |
| 2 | scalar sugar: `Nat` params/results as `UInt64`, `Bool` as 0/1, `match` `n+1` as value | alone ~17 (`add1 maximum isZero pred double triple quadruple timesTwelve zeroX times3`..); 4 of 6 book_u64 rows | FE + **SPEC question**: `Nat` is unbounded in Lean, `UInt64` wraps; strict-Lean-subset rule needs a bound side condition (old frontx used `n < 2^64`) | M | #3 (these programs use `>`, `<=`) | open |
| 3 | comparison/boolean ops `> >= <= != && \|\| !`, `(cond)` parens | NN-4 9 probes + NN-5 2; every book scalar row; lean-align everywhere | FE (new token codes, ParSpec alternative, ParInv/emitter proofs reorder slots) | M (FRONTNARROW: "multi-day", stopped) | – | open (tried, stopped on `keep_round1_frontnarrow` §4) |
| 4 | inductives / enums + `match` on constructors | needed by 300 (with #1), alone 31; survey: ~22 book rows (`Pos`, `BinTree`, `Weekday`); lean-align: 24 in part 2 (`Tag` 9 ctors, `Mate`), 0 in part 1 | CG + bridge; enums = tag word (no heap); recursive = heap | L | #1; recursive: MEM | open |
| 5 | `Option` / `Except` / `Sum` | needed by 101, alone 3; ~22 book rows; lean-align ~790 `Option` (e.g. `Option (Placement × Int)`) | CG: tag + payload slots, no heap (MEMORY_DESIGN §2); needs `Option` constants in tinyg | M | #4 (enum case), #1 for payloads | open |
| 6 | non-byte `List α` (cons, patterns, `flatMap`, results) | needed by 196, alone 8; ~27 book TCO/view rows; lean-align ~3,400 (mostly spec, executable in hit lists) | MEM (heap cells) | L | #4, MEM; structural recursion (#10) rides on it | open |
| 7 | `Array`, `ByteArray` beyond `Buf` (generic elem type, nested `Array (Array ..)`, `a[i]!`, `extract`, `++`) | book 15, alone 0; lean-align ByteArray ~1,500/2,444, Array ~2,800/3,500, `Array (List (Array Nat))` | MEM: no freeing, one global capacity κ=2^21 (≈16 MiB per `bnew`; a DP with a `bnew` per row dies at ~64 rows) | L | MEM design (alloc/free, per-buffer capacity, ownership of nested bufs) | open |
| 8 | `Int` (signed `< / % min max`, `toNat`) | needed by 44, alone 2; BOOK_SURVEY3: 23 blocked rows (old front ends); lean-align Int ~1,470/1,260 ("core"); ksw port done by hand as two's complement + 2^63-bias compare | CG-small (signed compare/div/mod; add/sub/mul share bits) + `Int` typing in Sem (**SPEC**-adjacent) | M | – (scalar only; does **not** need MEM) | open |
| 9 | polymorphism `α` / monomorphisation | needed by 191, alone 3; 141 of 274 non-compiled BOOK_SURVEY3 rows | FE (instantiate at use, one copy per type) | M | #1/#4 for non-scalar instances | open |
| 10 | type classes / instances (static resolution) | needed by 94, alone 0; lean-align: `GRead`, `LookG`, `Look`, `GPk` (12 instances); BOOK_SURVEY3 42 rows | FE (resolve statically, inline methods); alternative = hand monomorphise | M | #9 | open |
| 11 | `String` / `Char` (`String` = `List UInt8`?) | needed by 110, alone 7; BOOK_SURVEY3 13 blocked rows; lean-align: output text/`Tag.str`, else spec-only | FE if bytes; **SPEC/semantic guess**: Lean `String.length` counts codepoints, bytes ≠ chars | S–M | #6 if kept as list | open |
| 12 | `UInt8/16/32`, `USize` | book 3 alone 3; lean-align `UInt32` ~930/297, `UInt8` 140/524, `USize` 665/333 | CG-small (mask after op) | S–M | – | open |
| 13 | recursion shapes: structural on a value, `termination_by`, `partial`, mutual | book 57, alone 7; lean-align 96 `termination_by` (part 1), 126 (part 2) | structural on data = CG + #4/#6; `termination_by stop - i` = FE rewrite to fuel; mutual stays out (G5) | M–L | #4/#6 | partial: non-tail on fuel DONE on green (G5) |
| 14 | fuel-loop spellings and fuel expressions | NN-12 16 probes (`match n with`, `Nat.succ`, wildcard `\| 0, _`, order, `(n)`, fuel not first); NN-13 6 (`f (len' x + 1)`, `f x.length`) | FE (Ds before the loop recogniser); fuel expr needs a bound argument | M | – | open |
| 15 | `match` forms | NN-14 12 probes (multi-scrutinee, or-patterns, `match` as operand/let value, `match (a)`, tuple scrutinee) | FE | S–M each | #1 for tuple scrutinee | open |
| 16 | `do` / `let mut` / `for` / `Id.run` | monads/`do` needed by 44, alone 1; BOOK_SURVEY3 26 rows; lean-align `let mut` 44, `for` 14, `Id.run` 15 (incidental: desugars to fuel loops) | FE desugar for `for`/`let mut`; monads need #5, #17 | L | #5, #17, #10 | open |
| 17 | closures / `fun` / higher-order args | needed by 83, alone 1; NN-9 `fun` defs; lean-align 31 `Nat → Nat` args, `TierCfg` function fields | CG (closure alloc, MEM) or defunctionalise (FE) | L | MEM or defunctionalisation | open |
| 18 | pipeline sugar `<\|`, `$`, `\|>` | NN-9 (3 of 9) | FE | S–M | – | open |
| 19 | type ascription `(n : UInt64)`, `([] : List UInt8)`, `let v : T :=` | NN-2 5, NN-7 part, NN-11 part | FE; needs a typed-numeral token through ParSpec/NumSpec/NumP proofs | M–L ("multi-day") | – | open (tried, stopped on `keep_round1_frontnarrow` §3) |
| 20 | variable shift amounts `a <<< b` | NN-1 5 probes; PRELUDE_MATH had to write popcount/clz with shift-by-1 | CG + Sem + RV/ARM proofs | L | – | open |
| 21 | numerals: hex, CR LF, `_`, `0b`, ≥2^64 | NN-3 12, NN-15 1 (xform: hex 20/20, CRLF 21/21 programs rejected) | FE | S | – | hex + CR LF **on green (d2c5d0c9)**; `_` separators, `0b`/`0B`, `0o`/`0O` **done (keep_round1_lexsmall, FRONTNARROW §5, §6)**; ≥2^64 rejected deliberately |
| 22 | layout/strictness (Lean's offside rules) | gap was nano *accepting* layouts Lean rejects (31 probes) | FE | M | – | **on green (d2c5d0c9)**. Still narrow: newline-separated `let` (NN-7, 11/11 programs with lets), operand `if`/`let` (NN-6, deliberate rejection) |
| 23 | commands/attributes/namespaces: `namespace`, `open .. in`, `section`, `@[simp]`, `#eval`, `termination_by`, dotted names `x.y` | NN-10 13, NN-8 2; book/lean-align are namespaced throughout | trivia whitelist S each; qualified-name resolution L | S / L | – | open; `#eval` / `example` / `open .. in` are **not** lexer-level trivia (Lean must elaborate their term: FRONTNARROW §7), they need the parser; fixed on the way: `@[reducible, reducible]` was accepted though Lean rejects it (FRONTNARROW §8) |
| 24 | entry shape: `x` as a list value, defs after `m`, program without `def m` | NN-11 4; BOOK_SURVEY_2: any program lacking `m` rejected | ownership model (L) / entry rule (spec) | L | ownership design | open |
| 25 | math library `min max pow gcd isqrt log2 mulmod powmod popcount clz` | owner request | none: nano source prepended (no import mechanism) | – | – | **on green (d2c5d0c9)** (proofs vs Lean's defs) |
| 26 | scale limits: 511 defs, 16,384 nodes, input ≤2^20, frame ≤250 words | lean-align: ≈1,300 defs in part 1 alone; mapper ~600 | SPEC (limits) | M | – | open |
| – | out of scope: dependent types (94 needers, BOOK_SURVEY3 60 rows), `Float` (6/8), `IO`/files, `Task.spawn` (replace by sequential) | | | | | not planned |

## Ranking (by programs freed; guesses where noted)
Book first (alone, then needed-by), lean-align noted where it differs.
1. **Structures + inductives/enums** (#1, #4): needed by 300, alone 31 (largest). Non-recursive ones need no heap.
2. **Scalar sugar + comparisons** (#2, #3): ~17 alone, and comparisons are in nearly every other row. Cheapest large unblock, but #3 was already tried and stopped as multi-day; #2 has an open Spec question.
3. **Non-byte `List α`** (#6): needed by 196, alone 8. Waits on MEM.
4. **Polymorphism + classes** (#9, #10): needed by 191 / 94, alone 3 / 0. FE only, but frees little without #1 and #4.
5. **`String`/`Char`** (#11): needed by 110, alone 7; `Option`/`Except` (#5): needed by 101, alone 3.
For lean-align kernels (not the book) the order is different (guess from assess notes): `Int` (#8), `Array`/`ByteArray` (#7), structures (#1), `UInt32/8` (#12), then scale (#26) and classes (#10). The one ported kernel (ksw `bandEnd`, 37 lines) already works with plain `UInt64` and a `Buf`.

Shared prerequisites:
- **MEM design** (no freeing, fixed κ, ownership of nested buffers): #6, #7, #17, recursive part of #4, #24. Decisions are with the owner (MEMORY_DESIGN §8); consolidation phase says no memory work until the simplify steps finish.
- **#1 + #4** gate #5, #16 and tuple-scrutinee `match`.
- **#3** gates #2 (and the ~17 scalar book rows).
- `Int` (#8) is scalar only; I found no evidence it waits on MEM (guess, ksw does signed arithmetic in `UInt64`).
- Any new syntax changes `B2.bin` and its fixpoint, and must keep the Lean-subset and self-hosting invariants (ROADMAP); the consolidation phase currently bars new features (ROADMAP "STOP adding").

Caveat: BOOK_SURVEY3 (85/359 compiled) measured the old frontx front ends, not nano, so only its blocker buckets are used here.

## How to update
- A probe fails for a new reason: add a row (or a count to an existing row, with probe names and the source note). Do not renumber; append.
- A branch lands on green: set the status to `done on green` (commit/branch name) and re-run the 35-probe set (BOOK_SURVEY_2) and `Testing/nano/narrow/probe.py` to refresh the counts.
- A feature is tried and stopped: keep the row, status `open (tried, stopped: <note>)`.
- Mark estimates as guesses; keep this file to 1–2 pages.
