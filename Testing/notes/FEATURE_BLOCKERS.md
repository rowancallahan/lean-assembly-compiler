# FEATURE_BLOCKERS: language features that block real Lean programs from compiling with nano

> **MUST COME BACK TO:** `Nat`/`Int` (rows #2, #8) may stop at 64 bits only for now: MUST_FIX_NAT_64BIT.md.

Running list, started 2026-12-05 from green `keep_round1_final-green` @ 0d0a153; refreshed 2026-12-10 against green @ afd07e0a (x86-64 target, operator table, structure cleanups, basic heap freeing). Sources named below that are not on green (BOOK_SURVEY*, NANO_NARROWER, MEMORY_DESIGN, `Testing/nano/narrow/`) live on branches: see the "Branch-only work" table in ARCHIVE.md. Probes (book programs, lean-align kernels) are evidence only; we are not porting them.
Counts are heuristic (regex scans, one-feature probes) and the sources use different units; every number says which. **Guess** = my estimate, not measured.

## Refresh 2026-12-27 (wave1 @ b7e519d8); the older tables below keep their old counts
Programs nano rejects and Lean accepts, each with ALL its blockers: `Testing/blockers/blockers.csv` (390 lines; README there to rerun).
* **book** 319: functions of *Functional Programming in Lean* @ 0abeea5, as BOOK_SURVEY3 (359) minus 12 whose file and 27 whose def did not
  elaborate alone, and 1 with no blocker left. Blockers are read from Lean's elaborated terms; 10 random rows checked by hand. The missing `m` is not counted.
* **small** 71: 64 one-feature probes and 7 kernels in natural spelling, blockers assigned by hand. Probes are spellings, not programs people wrote.
* The trial's "124 real programs" are not a separate set: they are the probes and natural kernels nano rejected on c20cb515 (33 of the 124 are not valid Lean).

"Only blocker" = nothing else is missing once structures, enums, `Option` / `do`, written types and named operators exist (counted as done; so are `Bool`, `Except`, `Sum`). Those five alone free 11 of the 71 small programs.

| feature | need it (book + small) | only blocker | | feature | need it | only blocker |
|---|--:|--:|---|---|--:|--:|
| polymorphism | 182 + 1 | 13 | | type classes (own classes, instance arguments) | 41 + 1 | 1 |
| `List` of other things than input bytes | 146 + 1 | 0 | | generic monads (`m α`) | 26 | 0 |
| `Nat` as a value | 138 + 2 | 29 | | fuel-loop spellings, fuel expressions | 0 + 22 | 22 |
| function values (arguments, fields) | 80 + 1 | 0 | | `Array` | 16 + 2 | 1 |
| recursive types | 62 | 9 | | `termination_by`, `partial` | 12 + 2 | 2 |
| `String` / `Char` | 54 + 1 | 4 | | `Float` | 11 | 8 |
| dependent types, proofs as arguments | 51 | 1 | | the number rule (strictness) | 0 + 4 | 4 |
| `Int` | 50 + 1 | 7 | | small forms, 1 to 4 programs each | 0 + 25 | 25 |

**Few book functions have one blocker: 69 of 319.** Order that frees the most each time, book programs freed so far: `Nat` 29, recursive types 44, polymorphism 66,
`List` 113, function values 152, `String` 183.

| top five | size (guess) | stage | needs the types stage? |
|---|---|---|---|
| 1. `Nat` as a value | L | types, numerals, then checked operations that stop above 64 bits (NAT_TRIAL.md on keep_round1_trialexport did this without a compiler change, through Lean's term) | yes |
| 2. polymorphism | M–L | after types: one copy of the def per type used | yes |
| 3. fuel-loop forms | S–M | desugar: `match n with`, `Nat.succ` / `.zero`, `(n + 1)`, `(n : Nat) →` (15 programs). Fuel expressions (7) are apart: they need a semantics change (row 14) | no |
| 4. recursive types with `List` | L | types, codegen, memory (heap cells, no freeing today). `List` alone frees nothing; 102 of the 147 programs also need polymorphism | yes |
| 5. `Int` | M | types, signed compare and division | yes |

Function values are needed by more programs than `Int`, but free none alone; with polymorphism and `List` they free 39 (the step from 113 to 152).

**Lost to the number rule** (valid Lean over nano's types): 4 of the 516 probes, 0 of 14 natural kernels; the adversarial sets lose more (fun_probe 21, strictgaps 172).
Shortest per kind, in `def g (a b : UInt64) : UInt64`, `h : UInt64 → UInt64`: (A, all 4 probes) `a + (let c := b; c)`; (B) `let k := 3; let c := (match a with | 0 => b | _ => a); c + k`;
(C) `if 7 > 1 then a else b`; (D) `let k := 3; let c := a; match c with | 0 => k | _ => b`; (E) `let k := 3; k <<< a`; (F) `let k := 1; let c := a; let d := b <<< c; d + k`;
(G) `let c := (if a == 0 then 1 else h (b >>> 2)); c`; (H) `let v := (match a with | 0 => b | _ => a); let w := 10 - v; w`; (I) `let c := (let (p, q) := (a, 2); q); c + b`;
(J, no numeral) `let t := (if a < b then bnew else bnew); bsize t`.

## What nano supports today
`UInt64` scalars (`+ - * &&& ||| <<< >>> ^^^ / %`; a shift amount is any `UInt64` operand, taken mod 64 as in Lean: VAR_SHIFT.md), conditions in `if`: `== < > >= <= !=`, `&& || !`, `( )` (FEAT_COMPARE), `let x := e;`, `match` on a scalar literal (`| 0 => .. | _ => ..`), tail and non-tail self-recursion on a `Nat` fuel (G5), calls to earlier defs, `List UInt8` input and output, `Buf` (word array); prelude `rd len len' put bnew bsize bget bset bpush`; heap: a `bsize e` / `bget e i` whose buffer operand is not a variable gives its heap back (SCALAR_FREE; everything else is still a bump allocator with no freeing); entry `def m (x : List UInt8) : List UInt8`, ≤511 defs, ≤16,384 parser nodes, input ≤2^20 bytes. No user types, no `Nat`/`Bool`/`Int` outside fuel slots, no classes, no `fun`. (Sources: BOOK_SURVEY_2 probe table, NANO_NARROWER, green README, memory-design §1.) The older BOOK_SURVEY said `/ %` and non-tail fuel were rejected; BOOK_SURVEY_2 re-ran them and they are accepted.
Back ends: RISC-V (Sail), AArch64 (DeepMind, opt-in `ARM=1` gate) and **x86-64 on Kraken: done (opt-in)**: `Main/JointCloseX86.lean` `nano_theorem_x86`, `X86=1` gate, X86_STATUS.md; the Spec file is still a proposal pending owner review (TRUST_READ.md). A feature that adds J instruction kinds or codegen forms now has THREE targets to carry (RISC-V words, rv2arm/JArm, `JX86` + `X86K` block facts); features that only change the front end, or Gen's use of existing J instructions, do not.
Result so far: 13 of 35 one-feature book probes compile (BOOK_SURVEY_2); 0 of 21 verbatim book functions (every one has `Nat`/`Bool`/`List α`/user types in its signature, or lacks `def m`).

## Blockers
Category: **FE** front end only (lexer/desugar/parser + proofs, no new codegen) · **CG** needs codegen/Sem · **MEM** needs the memory design (MEMORY_DESIGN.md, owner decisions pending) · **SPEC** needs a Spec/ change (owner). Size S/M/L is a guess from file layout.
"Needed by" = programs that use the feature, "alone" = programs it frees with nothing else added; both from BOOK_SURVEY (474 non-IO book decls) unless marked. "NN-n" = NANO_NARROWER probes rejected (432 probes).

| # | feature | evidence (count, examples) | cat. | size | depends on | status |
|---|---|---|---|---|---|---|
| 1 | structures / records (+ projection, `⟨a,b⟩` match) | needed by 300, alone 31 (book, with inductives); lean-align: 50 structures part 1, 85 part 2 (`PGen`, `GW` 16 fields, `TierOut`) | CG (+ bridge: emitted stream must carry `inductive` decls; MEMORY_DESIGN §2 calls it the largest new bridge piece) | L | tuples as surface syntax; non-recursive ones are unboxed slots, no heap | open |
| 2 | scalar sugar: `Nat` params/results as `UInt64`, `Bool` as 0/1, `match` `n+1` as value | alone ~17 (`add1 maximum isZero pred double triple quadruple timesTwelve zeroX times3`..); 4 of 6 book_u64 rows | FE + **SPEC question**: `Nat` is unbounded in Lean, `UInt64` wraps; strict-Lean-subset rule needs a bound side condition (old frontx used `n < 2^64`) | M | #3 (these programs use `>`, `<=`) | open (not changed by OpTab or x86) |
| 3 | comparison/boolean ops `> >= <= != && \|\| !`, `(cond)` parens | NN-4 9 probes + NN-5 2; every book scalar row; lean-align everywhere | FE (new token codes, ParSpec alternative, ParInv/emitter proofs reorder slots). **OpTab (TABLES.md) helps only binary arithmetic/bit operators** (one row per `.bin` code 1..10, `OpOk`; a new single-word ALU operator ≈ 18 hand-edited files instead of ≈ 41, TABLES.md estimate). Comparisons are NOT a table: TABLES.md Part 2 (`CmpTab`, 25–30 files, 6–10 days) was scoped and stopped. A new comparison also needs an x86 branch kind (JX86 has beq/bne/bltu/bgeu/blt) | M (FRONTNARROW: "multi-day", stopped) | – | done 2026-12-26 on `keep_round1_compare` (FEAT_COMPARE.md): front end only (lexer tags 52-58 + a proven desugar stage that rewrites to `<`/`==`/xor/nested `if`), no parser, codegen or J change; narrow: `( ( c ) )`, `a > b >>> 1`, two numerals, comparisons outside `if` (#2) |
| 4 | inductives / enums + `match` on constructors | needed by 300 (with #1), alone 31; survey: ~22 book rows (`Pos`, `BinTree`, `Weekday`); lean-align: 24 in part 2 (`Tag` 9 ctors, `Mate`), 0 in part 1 | CG + bridge; enums = tag word (no heap); recursive = heap | L | #1; recursive: MEM | open |
| 5 | `Option` / `Except` / `Sum` | needed by 101, alone 3; ~22 book rows; lean-align ~790 `Option` (e.g. `Option (Placement × Int)`) | CG: tag + payload slots, no heap (MEMORY_DESIGN §2); needs `Option` constants in tinyg | M | #4 (enum case), #1 for payloads | open |
| 6 | non-byte `List α` (cons, patterns, `flatMap`, results) | needed by 196, alone 8; ~27 book TCO/view rows; lean-align ~3,400 (mostly spec, executable in hit lists) | MEM (heap cells) | L | #4, MEM; structural recursion (#10) rides on it | open |
| 7 | `Array`, `ByteArray` beyond `Buf` (generic elem type, nested `Array (Array ..)`, `a[i]!`, `extract`, `++`) | book 15, alone 0; lean-align ByteArray ~1,500/2,444, Array ~2,800/3,500, `Array (List (Array Nat))` | MEM: one global capacity κ=2^21 (8(κ+2) bytes ≈ 16 MiB per `bnew`; a DP with a `bnew` per row dies at ~64 rows). **Basic freeing done (SCALAR_FREE, on green afd07e0a)**: `bsize e` / `bget e i` with `e` not a variable restores the heap top, so `bsize (f bnew bnew)` per loop step runs in constant memory (fresh2 and loopfree: status 0 for n = 1…100,000 on 64 MiB; before: −1 from n=2). **Still no freeing** for: allocation inside a word-returning user call (`g (mk bnew)`; Gen has no result kinds), `bget b (g …)` with `b` a variable, BIN/IF operands and loop states, and buffers that stay live (the per-row buffers of a DP). κ is still global | L | MEM design for the rest (per-buffer capacity, ownership of nested bufs, result kinds in Gen for calls with word results) | partial: scalar-expression temporaries freed on green; rest open |
| 8 | `Int` (signed `< / % min max`, `toNat`) | needed by 44, alone 2; BOOK_SURVEY3: 23 blocked rows (old front ends); lean-align Int ~1,470/1,260 ("core"); ksw port done by hand as two's complement + 2^63-bias compare | CG-small (signed compare/div/mod; add/sub/mul share bits) + `Int` typing in Sem (**SPEC**-adjacent). Both native translators accept J's signed branch `blt`, kind 15 (ARM: ARM_BLT.md, `subs; b.lt`; x86: X86_BLT.md, `cmp; jl`); the source-level signed compare is still the 2^63-bias idiom, which Gen turns into `blt` | M | – (scalar only; does **not** need MEM) | open |
| 9 | polymorphism `α` / monomorphisation | needed by 191, alone 3; 141 of 274 non-compiled BOOK_SURVEY3 rows | FE (instantiate at use, one copy per type) | M | #1/#4 for non-scalar instances | open |
| 10 | type classes / instances (static resolution) | needed by 94, alone 0; lean-align: `GRead`, `LookG`, `Look`, `GPk` (12 instances); BOOK_SURVEY3 42 rows | FE (resolve statically, inline methods); alternative = hand monomorphise | M | #9 | open |
| 11 | `String` / `Char` (`String` = `List UInt8`?) | needed by 110, alone 7; BOOK_SURVEY3 13 blocked rows; lean-align: output text/`Tag.str`, else spec-only | FE if bytes; **SPEC/semantic guess**: Lean `String.length` counts codepoints, bytes ≠ chars | S–M | #6 if kept as list | open |
| 12 | `UInt8/16/32`, `USize` | book 3 alone 3; lean-align `UInt32` ~930/297, `UInt8` 140/524, `USize` 665/333 | CG-small (mask after op). Each new codegen form is proved for RISC-V, rv2arm/ARM and x86; the x86 target is in place, but its `X86Sem` block facts must cover any new J form | S–M | – | open |
| 13 | recursion shapes: structural on a value, `termination_by`, `partial`, mutual | book 57, alone 7; lean-align 96 `termination_by` (part 1), 126 (part 2) | structural on data = CG + #4/#6; `termination_by stop - i` = FE rewrite to fuel; mutual stays out (G5) | M–L | #4/#6 | partial: non-tail on fuel DONE on green (G5) |
| 14 | fuel-loop spellings and fuel expressions | NN-12 16 probes (`match n with`, `Nat.succ`, wildcard `\| 0, _`, order, `(n)`, fuel not first); NN-13 6 (`f (len' x + 1)`, `f x.length`) | FE (Ds before the loop recogniser); fuel expr needs a bound argument | M | – | partial (keep_round1_fefuel, FE_FUEL.md): several `_` in a clause and step clause first done in the desugarer, proven; open: `match n with` def form, `Nat.succ`/`.` (lexer), parens (parser), fuel not first (parser+codegen), fuel expressions (need a Sem/ExprSpec change: stopped) |
| 15 | `match` forms | NN-14 12 probes (multi-scrutinee, or-patterns, `match` as operand/let value, `match (a)`, tuple scrutinee) | FE | S–M each | #1 for tuple scrutinee | partly done (FE_MATCH.md): or-patterns of literals and two scalar scrutinees (literal or `_` patterns) are in, proved in the desugarer; `match (a)`, many literal arms, let value in parens / with `;` already worked. Open: operand `(match ..) + c` (parser), variables / or-patterns in two-scrutinee arms, 3+ scrutinees, `( 0 )` pattern, `match h :`, tuple scrutinee (#1) |
| 16 | `do` / `let mut` / `for` / `Id.run` | monads/`do` needed by 44, alone 1; BOOK_SURVEY3 26 rows; lean-align `let mut` 44, `for` 14, `Id.run` 15 (incidental: desugars to fuel loops) | FE desugar for `for`/`let mut`; monads need #5, #17 | L | #5, #17, #10 | open |
| 17 | closures / `fun` / higher-order args | needed by 83, alone 1; NN-9 `fun` defs; lean-align 31 `Nat → Nat` args, `TierCfg` function fields | CG (closure alloc, MEM) or defunctionalise (FE) | L | MEM or defunctionalisation | open; `fun` as a definition form (NN-9) is done (keep_round1_fefun, FE_FUN.md) |
| 18 | pipeline sugar `<\|`, `$`, `\|>` | NN-9 (3 of 9) | FE | S–M | – | done on keep_round1_fepipe (Testing/notes/FE_PIPE.md): lexer tokens + rewrite to application in the desugar stage, proven against `PipeSpec.pipe`; narrower than Lean in listed cases |
| 19 | type ascription `(n : UInt64)`, `([] : List UInt8)`, `let v : T :=` | NN-2 5, NN-7 part, NN-11 part | FE; needs a typed-numeral token through ParSpec/NumSpec/NumP proofs | M–L ("multi-day") | – | open (tried, stopped on `keep_round1_frontnarrow` §3) |
| 20 | variable shift amounts `a <<< b` | NN-1 5 probes; PRELUDE_MATH had to write popcount/clz with shift-by-1 | CG + Sem + RV/ARM proofs (original estimate, not re-measured). Since then: `<<<`/`>>>` are OpTab rows 6/7 and J `alu 6/7` is translated on all three targets (x86: `shl/shr r, cl`, J6 → rcx), so the machine side already takes a register amount. The numeral-only restriction was in the parser only (`ParSpec.pLoop`, Par1 task 49); Sem, codegen and the three targets needed no change (actual size S) | L | – | **done (keep_round1_varshift, VAR_SHIFT.md)** |
| 21 | numerals: hex, CR LF, `_`, `0b`, ≥2^64 | NN-3 12, NN-15 1 (xform: hex 20/20, CRLF 21/21 programs rejected) | FE | S | – | hex + CR LF **on green (d2c5d0c9)**; `_` separators, `0b`/`0B`, `0o`/`0O` **done (keep_round1_lexsmall, FRONTNARROW §5, §6)**; ≥2^64 rejected deliberately |
| 22 | layout/strictness (Lean's offside rules) | gap was nano *accepting* layouts Lean rejects (31 probes) | FE | M | – | **on green (d2c5d0c9)**; newline-separated `let` (NN-7) **done (keep_round1_feletnl, Testing/notes/FE_LETNL.md)**: accepted where Lean's `optSemicolon` accepts it, a stray `;` now rejected by the layout check, 46 probes vs Lean (`letnl_probe.py`). Still narrow: operand `if`/`let` (NN-6, deliberate rejection) |
| 23 | commands/attributes/namespaces: `namespace`, `open .. in`, `section`, `@[simp]`, `#eval`, `termination_by`, dotted names `x.y` | NN-10 13, NN-8 2; book/lean-align are namespaced throughout | trivia whitelist S each; qualified-name resolution L | S / L | – | **cheap part done (keep_round1_fetrivia, FE_TRIVIA.md)**: attribute names `simp`, `noinline`, `specialize` next to `inline` / `reducible`; an unnamed `section` … `end` between two definitions (before: only around the whole program); already there: comments, doc comments, `private`, `namespace N` … `end N` around the whole program. Still open: named sections, `protected`, namespaces between definitions and dotted names (L), `termination_by`; `#eval` / `example` / `open .. in` are **not** lexer-level trivia (Lean must elaborate their term: FRONTNARROW §7), they need the parser; fixed on the way: `@[reducible, reducible]` was accepted though Lean rejects it (FRONTNARROW §8) |
| 24 | entry shape: `x` as a list value, defs after `m`, program without `def m`; **a def whose first lone `List UInt8` parameter is a buffer** (helper with `o` but no input) | NN-11 4; BOOK_SURVEY_2: any program lacking `m` rejected; KERNELS: 13 of 28 kernels pass `x` to `w8` / `dec` for this | list parameter: **FE, statement-level grammar** (`ParSpec.pickPs`: the first lone `List UInt8` parameter is the input, by position; not a name rule, not ownership, not codegen); `x` as a value: ownership / memory model (L); entry rule (spec) | list parameter M (guess 6–10 days, Par1 + layers 2–3); rest L | list parameter: owner choice of the rule (LIST_PARAM.md §4: token criterion, or ordered choice which needs parser completeness); rest: ownership design | open. List parameter: rule found, **not lifted** (LIST_PARAM.md, `keep_round1_listparam`): already free are names, input position, any number of buffers after the input, buffers in tuples; workaround without `x`: buffer as a pair component (`UInt64 × List UInt8`); probes `Testing/nano/listparam/` |
| 25 | math library `min max pow gcd isqrt log2 mulmod powmod popcount clz` | owner request | none: nano source prepended (no import mechanism) | – | – | **on green (d2c5d0c9)** (proofs vs Lean's defs) |
| 26 | scale limits: 2,048 defs (was 512) with 8,192 parameters in total (was 4,096), 16,384 nodes per def, input ≤2^20, frame ≤250 words | lean-align: ≈1,300 defs in part 1 alone; mapper ~600 | def cap: parser only, no SPEC change; the rest SPEC (limits) | M | – | partial: def cap raised (DEF_CAP.md); nodes, input, frame open |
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
- **MEM design** (fixed κ, freeing beyond scalar-expression temporaries, ownership of nested buffers): #6, #7, #17, recursive part of #4, #24. SCALAR_FREE removed the cheapest case only; it does not change the ranking below, because the blocked programs need live buffers (lists, nested arrays, closures), not temporaries. Decisions are with the owner (MEMORY_DESIGN §8, branch `keep_round1_memory-design`; ARCHIVE.md); the consolidation phase's "no memory work" was relaxed for SCALAR_FREE only.
- **#1 + #4** gate #5, #16 and tuple-scrutinee `match`.
- **#3** gates #2 (and the ~17 scalar book rows).
- `Int` (#8) is scalar only; I found no evidence it waits on MEM (guess, ksw does signed arithmetic in `UInt64`).
- Structure work (STRUCTURE_2, TABLES): `ObsRel`/`ObsMem` (one observation record for the four J ↔ machine relations), `armDM_lift`, named `HRel`/`FrameOK` fields and `OpTab` make a new J-level observation field or binary operator touch fewer files. They do not remove the front-end cost of #2, #3, #15, #19 (hand-proved lexer/parser).
- Any new syntax changes `B2.bin` and its fixpoint, and must keep the Lean-subset and self-hosting invariants (ROADMAP); the consolidation freeze on new features (ROADMAP "STOP adding") was lifted by the owner on 2026-12-26. Each back end re-runs its gate; `ARM=1` and `X86=1` are opt-in steps of `main_checks.sh`.

Caveat: BOOK_SURVEY3 (85/359 compiled) measured the old frontx front ends, not nano, so only its blocker buckets are used here.

## How to update
- A probe fails for a new reason: add a row (or a count to an existing row, with probe names and the source note). Do not renumber; append.
- A branch lands on green: set the status to `done on green` (commit/branch name) and re-run the 35-probe set (BOOK_SURVEY_2) and `Testing/nano/narrow/probe.py` (branch `keep_round1_narrow` only, ARCHIVE.md) to refresh the counts.
- A feature is tried and stopped: keep the row, status `open (tried, stopped: <note>)`.
- Mark estimates as guesses; keep this file to 1–2 pages.
