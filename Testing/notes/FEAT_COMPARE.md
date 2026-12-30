# FEAT_COMPARE: more conditions in `if` (branch keep_round1_compare)

FEATURE_BLOCKERS row #3. Work started 2026-12-26, after the owner lifted the feature freeze.

## What is new
An `if` condition may now use `<`, `==` (as before), and also `>`, `>=`, `<=`, `!=`, `&&`, `||`, `!` and parentheses
`( c )`. They mean exactly what Lean means for `UInt64`: `&&` binds tighter than `||`, `!` applies to the comparison
that follows it (`! a < b` is `!(a < b)`), comparisons are not chained.
Example: `if a > b && c != d || ! ( a <= d ) then 1 else 0`.

The spellings `=` `≠` `≤` `≥` `∧` `∨` `¬` came later: FE_PROP.md.

## How it works: front end only
- The lexer (Lex2 `s4`/`s5`, spec `Lex2Spec.opTable`) gives the new tokens tags 60..66 (52..58 on the branch; renumbered at the merge: fepipe uses 52, 53).
- A new desugar stage (Dsg `t41`, spec `DsSpec.cmpDs`) runs between the scope frame and the `match` desugar. It rewrites
  each new condition into what nano already had, `<` and `==` with numerals 0/1 and nested `if`s:
  - `a > b` stays (since `FE_GT.md`; before that both sides were xor-ed with 2^64-1 and compared with `<`);
  - `<=` / `>=` are the negation of `>` / `<`; `!=` is the negation of `==`; `!` flips which branch is taken;
  - `&&` and `||` become nested `if`s giving 0 or 1, and the outer condition tests that value `== 1`.
  A program whose conditions are all a single `<` or `==` is left exactly as it is (`noRw`, the fast path). So
  `B2` changes only by the new code in C itself, and C's own source still desugars to itself
  (`noRw_C`, checked by the kernel).
- The parser, ParSpec, Gen, J, the three back ends and all codegen proofs are unchanged. No new J instruction.

Why here: a rewrite before the parser costs one new proof file (CmpSound, ~1,150 lines: the transducer `t71` equals
the spec `cgo`) plus the token-shape proof (DsTok: the output has whole tokens). Doing it in the parser/codegen
would touch ParSpec, the parser invariants and emitter, and add branch kinds on RISC-V, ARM and x86 (x86 has no
`bgtu`); TABLES.md estimated that path at 25-30 files.

## A name followed by `!` (since 2026-12-29 also by `%`, for a name of 4 or more letters without a digit: `value_of%` is a word of Lean's)
In Lean `!` (and `?`) may end a name, so `a!=c` is the name `a!` then `=c`, which Lean rejects. The lexer now rejects
a name or keyword followed directly by `!` (`LexSpec.step`, word branch; `Lex2.s9`; proof in `Lex2Sound.s9_sound`).
`?` was already rejected (no nano token starts with it). `a != c`, `a !=c`, `5!=c` and `(a)!=c` are accepted, as in
Lean. This rule is separate from the reserved-word check.

## The 512-def limit (x86 self-host)
nano accepts at most 512 defs in one program. The x86-64 self-host source `self_X` (C + the JX86 translator) had 499
on base. The first version of this stage added 21 defs (520) and B2 rejected `self_X` (status 1, empty output; not a
memory limit). Small helpers now share defs through a selector argument (`t25 j`, `t70 j`, `t28` with a mode), so
the stage adds 11 defs and `self_X` has 510. Only 2 slots are left: the next front-end feature that adds defs to C
will hit this limit again unless the def limit is raised or C's defs are merged.

C's source uses no `%` or `/` (the self-host certificates have no rule for them), so the stage writes `x % 2` as
`x &&& 1` and `x / 2` as `x >>> 1`. SelfInPath gained two steps (`t27`, `t41` on no tokens) and shifted def indices.

## Proofs
- `Lex2Sound`: the lexer code equals the extended `opTable` spec.
- `CmpSound.t41_sound`: the code `t41` equals the spec `cmpDs`; `CmpSound.t10_sound`: the whole desugar `t10` equals
  `DsSpec.ds` (same statement as before).
- `DsTok.ds_tokWF`: the desugar output is still a token buffer (new `TokC`, `cgo_frag`, `noRw_tokL`).
- `DsTok.ds_id` gained the hypothesis `noRw ...`; SelfC and Expr/SelfSrc discharge it with `decide +kernel`.
- No sorry, admit, native_decide or new axiom. Spec/ is unchanged. Headline statements are unchanged in text. They
  mention `NoCap` -> `pOf` -> `DsSpec.ds`, so the set of programs nano gives a meaning to is now larger. For programs
  nano accepted before, every condition is a single `<` or `==`, so `ds` takes the unchanged path.

## Tests
`Testing/nano/v2self/fuzz/cmp_probe.py` (run by `main_checks.sh` fuzz_lean): 63 programs elaborated by real Lean and
compiled by B2 (RISC-V) and GA_arm (ARM) under qemu (and N_x86 with X86=1). It covers every operator alone, under `!`
and in parentheses; mixed `&&`/`||`/`!` chains; else-if chains; conditions inside operands; texts Lean rejects. The
two-operand programs try all 25 pairs of 0, 1, 7, 2^64-2, 2^64-1; the four-operand ones all 81 choices of 0, 1, 2^64-1.
Result (63 probes, including the `a!=c` forms): 0 FAIL, 4 narrow (see below).

## Not done (narrow: Lean accepts, nano rejects)
- A doubled group `( ( a > b ) )`.
- `a > b >>> 1`: after the rewrite the shift sits next to a numeral, which NumSpec already rejects.
- `3 > 2` (two numerals): rejected after the rewrite; not looked into further.
- A comparison outside an `if` condition (`let c := a > b`, `Bool` values): needs `Bool` (row #2).
