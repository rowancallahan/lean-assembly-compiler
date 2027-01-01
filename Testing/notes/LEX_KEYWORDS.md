# LEX_KEYWORDS: Lean keywords are not names (keep_round1_lexkw)

Bug: nano accepted Lean keywords (`fun`, `do`, `Type`, `sorry`, `with`, ...) as `let` names, parameter names and def
names, and it accepted `'x` names, `_` as an expression (`let _ := a ; _ + b`), and the match patterns `| match =>` and `| with =>`. Lean
rejects every one of these, so nano was not a strict subset of Lean.

## The word list (164 words)
Testing/scripts/kwres_gen.py holds the list. It was derived from Lean 4.35.0-rc3: every identifier-shaped token in
Lean's token table (dumped with `import Lean`) was probed with plain `lean` (no import, as a nano program is) as a `let`
name, a parameter name and a def name. 181 words are rejected in all three positions. The list leaves out `_` and the
words nano already lexes as keywords (def let if then else end namespace section open private match with), which
leaves 168; since then `have` and `fun` became nano keywords and `rfl` (a `match_pattern`, so no pattern variable) was added: 167. For enums and `Bool`, `true` and `false` were added
(Lean accepts them as local names, nano refuses them: they are values of `Bool`) and `inductive` became a nano keyword: 166; since `Bool`, `true` and `false` are nano keywords, too: 164; `deriving`: 163. The classes `BEq`, `DecidableEq`, `Repr`, `Inhabited` are nano keywords, not words of this list. Lean accepts these, and nano keeps them as names: `this`, `fun_prop`, `only`, and
keyword-prefixed words (`fun1`, `doit`, `inx`). Words starting with `'` are also rejected.

## Rules
- Lexer spec (Nano/Lexer/Lex2Spec.lean `step`): the identifier rule fails on `KwRes.reserved w`, which holds for
  any of the 164 words and for any word starting with `'`. The list is in its own file, Nano/Lexer/KwRes.lean (trusted
  spec, generated).
- Lexer code (Nano/Lexer/Lex2.lean): `s84` (the `'` test, then the keyword table `s83` = s85 + s86 + s87 + s88) runs on
  the word as 4 packed 8-byte words (`s82`/`s81`). The table is split into parts of 4000 bytes or less: a single s83
  hit the SrcLink kernel check's recursion limit. Soundness: Nano/Lexer/KwResSound.lean (`s83_all` by
  `decide +kernel` over the list, and `s84_res`) and Lex2Sound's 14-case.
- Desugaring, `match` / `with` (DsSpec `ds0`, Dsg `t20`/`t11`): the output may hold no `match` or `with` identifier token
  (`noMatch`), and the match-free fast path requires the same of its input. So neither word is ever a name.
  Proofs: DsSound `t11_sound`/`t20_sound`, and `noMatch_C`/`noMatch_CE` (SelfC, SelfSrc) for C's own source.
- Desugaring, `_` (DsSpec `holes`, Dsg `t80`; the last step, `ds` = `dsM` then `holes`): a `_` where Lean reads a binder
  (`zone`: from `let` to `:=`, in a def's header after its name, from `|` to `=>`) becomes the identifier `#`, which no
  text can spell. Any other `_` (an expression, a def's name) is rejected. `#` is as long as `_`, so `t80` writes it in
  place: same length, no allocation. Proofs: HoleSound.lean (`t80_sound`, `t10_sound`), DsTok `holes_tok`,
  `noWild_C`/`noWild_CE`.
- With keep_round1_fefuel: its `dsW` (distinct names for the `_` of fuel patterns) runs before `holes`, which then
  should find only the `_` of lets and headers (not yet built together). Both branches name the match stage `dsM`/`t50` and define the same `noWild`.

## `_` against the base (52b8f82f)
The first version of this branch (0a586b99) rejected every `_` but a match's `| _ =>`. probe_count.sh showed no loss (507
probes, 349 accepted by both compilers): its set has no program with an accepted `_` binder. Direct probes did: 18 programs
that base compiles with Lean's output were lost (`let _ :=`, `_` parameters, `(a, _)` in lets and arms, `_` in fuel
patterns). With `holes`: 0 lost. The uses of `_` as an expression or def name that base wrongly accepts are all rejected.
As on base, nano still rejects `let _ : T := e`, triples, and two `_` in one fuel clause (fefuel adds the last one).

## Tests
Testing/nano/v2self/fuzz/kw_probe.py (main_checks fuzz_lean), 588 probes. Lean and nano (RV B2, native A64 GA_arm, and
N_x86 under X86=1) must both reject: each of the listed words, `match`, `with`, `_`, `'x`, `'a'` and `'` as a let name, a
parameter and a def name (`_` there is also used as a value), the arm patterns `match` / `with`, and `_` as an
expression after each kind of `_` binder. Both must accept, with the same output: `this`, `fun_prop`,
`fun1`, `doit`, `inx`, `only`, `at1`, `with_`, `match1`, `x_` in the three positions, and `_` in each binder position.
The 18 lost programs are now probes for keep_round1_wave1's probe_count.sh: Testing/nano/probeset/feature/wild_*.lean. Their
verdicts on green 52b8f82f are in Testing/nano/probeset/baseline_wild.txt; append it to that branch's baseline.txt when merging
(probe_count.sh stops on a probe without a baseline line). Against that baseline 0a586b99 loses 18, this branch 0.
`kwres_gen.py --check` (the generated step) checks that KwRes.resWords and C's table match the list.

## Names Lean checks (2026-12-28)
Some names are no keywords and no constants, and Lean refuses them all the same, in some places. nano accepted them until now: a wrong accept, no wrong value.

| name | where Lean refuses it | why (Lean 4.35.0-rc3) |
|---|---|---|
| `main` | a def at the root whose type is not `IO`; not a loop (no code is made for it), `private`, or in a namespace | Compiler/LCNF/Main.lean |
| `_root_` | a def | Elab/DeclModifiers.lean |
| `enumToBitVec`, `enumToBitVec_le`, `eq_iff_enumToBitVec_eq` | a def, a pattern, a field, a constructor | reserved endings, no test that something stands before them: Meta/Tactic/BVDecide/Normalize/Enums.lean |
| `_unsafe_rec` | a def that is used | the compiler's mark for a second version of a def |
| `_hyg` | nearly everywhere, also a `let` and a parameter | the mark of a macro's names |
| `rec` | after `let` and `have` | `let rec` |
| `given`, `requires`, `ensures`, `throws` (since 4.37) | a def's parameter | the contract clauses, Parser/Command.lean |

`main` is in the table of root names (`names/gen_names.py`, EXTRA), so only a def may not have it. The others are in the lexer's list (`kwres_gen.py`, CHECKED) and refused everywhere:
simpler than a rule per place, and it covers what is added later (fields, constructors). Valid programs lost: those that use one of them where Lean accepts it, and a loop, `private` or
namespaced `main`. No program in this repository does.

**How the list was found:** every identifier in the string and name literals of Lean's source (15,755) in 16 places that bind a name, against real Lean
(`Testing/nano/attack/brute_names.py` on keep_round1_attack). Fine as they are: `eq_1`, `eq_def`, `induct`, `match_1`, `sizeOf_spec`, `_x`, `__x`, `_main`.
Redo it with a new Lean version. Test: `fuzz/kw_probe.py` (step fuzz_lean); with the compiler before this change it reports 31 gaps.
