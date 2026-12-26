# LEX_KEYWORDS: Lean keywords are not names (keep_round1_lexkw)

Bug: nano accepted Lean keywords (`fun`, `do`, `Type`, `sorry`, `with`, ...) as `let` names, parameter names and def
names, and it accepted `'x` names, `let _ := a ; _ + b`, and the match patterns `| match =>` and `| with =>`. Lean
rejects every one of these, so nano was not a strict subset of Lean.

## The word list (168 words)
Testing/scripts/kwres_gen.py holds the list. It was derived from Lean 4.35.0-rc3: every identifier-shaped token in
Lean's token table (dumped with `import Lean`) was probed with plain `lean` (no import, as a nano program is) as a `let`
name, a parameter name and a def name. 181 words are rejected in all three positions. The list leaves out `_` and the
words nano already lexes as keywords (def let if then else end namespace section open private match with), which
leaves 168. Lean accepts these, and nano keeps them as names: `this`, `true`, `false`, `fun_prop`, `only`, and
keyword-prefixed words (`fun1`, `doit`, `inx`). Words starting with `'` are also rejected.

## Rules
- Lexer spec (Nano/Lexer/Lex2Spec.lean `step`): the identifier rule fails on `KwRes.reserved w`, which holds for
  any of the 168 words and for any word starting with `'`. The list is in its own file, Nano/Lexer/KwRes.lean (trusted
  spec, generated).
- Lexer code (Nano/Lexer/Lex2.lean): `s84` (the `'` test, then the keyword table `s83` = s85 + s86 + s87 + s88) runs on
  the word as 4 packed 8-byte words (`s82`/`s81`). The table is split into parts of 4000 bytes or less: a single s83
  hit the SrcLink kernel check's recursion limit. Soundness: Nano/Lexer/KwResSound.lean (`s83_all` by
  `decide +kernel` over the list, and `s84_res`) and Lex2Sound's 14-case.
- Desugaring (DsSpec `ds0`, Dsg `t20`/`t11`): the output may hold no `match`, `with` or `_` identifier token
  (`noMatch`), and the match-free fast path requires the same of its input. So `match` and `with` are names nowhere,
  and `_` is allowed only as a match arm's wildcard. Proofs: DsSound `t11_sound`/`t20_sound`, DsTok `ds_id`, and
  `noMatch_C`/`noMatch_CE` (SelfC, SelfSrc) for C's own source.

## Narrowing (allowed: Lean accepts these, nano now rejects them)
`let _ := ...`, `( _ : T )` binders and `_` inside a tuple pattern. C's source uses none of them, and none of the
168 words.

## Tests
Testing/nano/v2self/fuzz/kw_probe.py runs in main_checks fuzz_lean. It tries each of the 168 words, plus `match`,
`with`, `_`, `'x`, `'a'` and `'`, as a let name, a parameter and a def name, plus three match-pattern texts: Lean and
nano (RV B2, native A64 GA_arm, and N_x86 under X86=1) must both reject. It tries `this`, `true`, `false`,
`fun_prop`, `fun1`, `doit`, `inx`, `only`, `at1`, `with_`, `match1` and `x_` in the same three positions, plus a match
with a `_` arm: both must accept, with the same output. 562 probes: 0 FAIL, 0 narrow. `kwres_gen.py --check` (part
of the generated step) checks that KwRes.resWords and C's table match the list.
