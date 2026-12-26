# LAYOUT — Lean's offside rules in nano (keep_round1_strict-layout, 2026-12-05)

nano used to accept texts whose layout Lean rejects (ROADMAP "LAYOUT strictness"; survey and WIP spec on
keep_round1_layout @ 530ee096, archive/G5_DESIGN.md §16). This branch closes the gap: C (RISC-V `B2`, native ARM
`GA_arm`), the native generator `genNano` and the front-end hypothesis `emitXs` now reject every text that fails
`LaySpec.layOk`, and `layOk` rejects every layout Lean rejects among the probes and the rules below.

## The rules (Lean 4.35.0-rc3, Lean/Parser/Term.lean)
Lean checks columns against a *saved position* (`withPosition`); parentheses clear it (`withoutPosition`). In nano's
subset the positions are: the declaration's first token (doc comment, `@[`, `private` or `def`), a `let` (`withPosition
("let" letDecl)`, until its `;`), and a match's first `|` (`matchAlts` = `withPosition (many1Indent matchAlt)`, a term
`match` or a fuel def's arms, until the `)` of its depth, the next declaration or the end).
| rule | Lean | nano (`LaySpec`) |
|---|---|---|
| R1 | `argument` = `checkColGt`: an argument right of the saved position | a token that can be an argument (identifier, number, `(`, `[`) right after one an argument can follow (identifier, number, `)`, `]`) is right of EVERY position saved at its paren depth (Lean: the innermost; the declaration's only at depth 0) |
| R2 | `many1Indent`: every later arm `checkColGe` the first `|` | an arm `|` at or right of its match's first `|`; it belongs to the innermost open match at its depth (as `Dsg` desugars), else it opens one (fuel defs) |
| R3 | `matchAlt`: the right-hand side `checkColGe` the first `|` | the token after `=>` at or right of its match's first `|` |
| W | `argument` = `checkWsBefore`: whitespace (or a comment) before an argument | an argument start does not touch a preceding identifier, number, `)` or `]` |
Keywords (`if then else let match with`), operators, `:=`, `=>`, `,` are never arguments, so `else`, `+ b`, a let
value or a def body on the position's column are Lean-valid and accepted. Columns count codepoints; comments are
trivia (doc comments with Lean's whitespace skip after the opener, as `LexSpec.docWs`).

## Code and proof (all below Spec/)
| file | what |
|---|---|
| Nano/Lexer/LaySpec.lean | the spec `layOk` (a byte scanner over `St`: column, line start, previous-token kind, saved positions) |
| Nano/Lexer/Lay.lean | C's check `l10` (nano subset; state Buf: scalars at 0-8, positions from 9, 4 words each with the depth's running `lim`) |
| Nano/Lexer/LaySound1-3.lean, LaySound.lean | `l10_eq : C.l10 x = bv (LaySpec.layOk x)` (texts < 2^32 - 8 bytes), `l10_sound`; standard axioms |
| Nano/Main/SemDefs.lean | `mC x = if C.l10 x == 1 then C.g41 x (…) else []`, `mC_ne` |
| Nano/Main/NativeNano.lean | `genNano` gated the same way |
| Nano/Expr/ExprSpec.lean, ChkEmit.lean | `emitXs` ends with `unless LaySpec.layOk src do throw "layout"`; `emitXs_lay` |
| build_self_S.py, native_arm/build_self_A.py, expr/build_E.py | the drivers gate on `l10` (C, GA_arm, E) |
The headline statements are unchanged (bytes); `emitXs` (a statement word) is stricter: its accepted texts now satisfy
`layOk` (`emitXs_lay`). `pOf` / `srcRun` (the meaning) stay layout-agnostic: a layout-bad text means what its tokens
mean, but no compiler accepts it.

## Evidence
* Testing/nano/v2self/fuzz/layout_probe.py (main_checks fuzz_lean step): 50 probes against REAL Lean, both compilers;
  31 Lean-rejected layouts (R1 17, R2 5, R3 4, W 5) all rejected, 19 Lean-valid ones all accepted (0 GAP, 0 narrow).
  The WIP survey's 8 GAPs are among them; 12 more were found here (let values, arm right-hand sides, fuel arms, W).
* `fuzz_syntax.py` mutants include a layout family (a dedented body line, an argument glued to its function); every
  accepted mutant goes through `lean_check.py` (LAYOUT class).
* Corpus accepted unchanged: C's source (self_S), self_A, examples, examples_syntax, native_arm/edge, align kernels.
  Differential test C vs spec on 3,500 random layout mutants of the corpus and probes: 0 differences (before the proof).

## Limits (stricter than Lean, deliberate)
R1 checks every position saved at the token's paren depth, not only the innermost: an argument right of the innermost
`|` / `let` but at or left of an enclosing one of the same depth is rejected, which Lean accepts. No probe, corpus
program or fuzz program hits it.
