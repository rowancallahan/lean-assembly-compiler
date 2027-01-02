# FE_PIPE: pipeline sugar `<|`, `$`, `|>` (FEATURE_BLOCKERS row 18)

Branch `keep_round1_fepipe`, base `keep_round1_final-green` @ 52b8f82f. Front end only.

## What nano accepts now

| text | read as | Lean's rule (Init/Notation.lean, 4.35.0-rc3) |
|---|---|---|
| `f a <| x` | `f a ( x )` | `syntax:min term " <| " term:min`, macro `f args <| a` → `f args a` |
| `f a $ x` | `f a ( x )` | `syntax:min term atomic(" $" ws) term:min`, the same macro |
| `x |> f a` | `f a ( x )` | `syntax:min term " |> " term:min1`, macro `a |> f args` → `f args a` |

`x` after `<|` / `$` runs to the end of the term (the next `)`, `;`, `then`, `else`, `with`, `|`, `=>`, `:=`, `def`, end of
text), so `<|` is right-associative and binds weaker than every operator: `f <| g <| a + 1` is `f ( g ( a + 1 ) )`.
`|>` is left-associative: `a + 1 |> g |> f` is `f ( g ( a + 1 ) )`. Both work inside parentheses, `let` values, `if`
branches, match arms and scrutinees, and across lines.

## How

1. Lexer (`LexSpec.opTable`, `Lex2.lean` `s4`/`s5`): `<|` and `$` followed by a space are token 52, `|>` is token 53.
   Longest match is kept: `<<<`, `|||`, `||` come first.
2. Layout (`LaySpec`, `Lay.lean`): `|>` and `<|` are two-byte operators. Before, `|` followed by `>` would have been
   read as a match-arm bar.
3. Desugar stage (`DsSpec.ds`): scope frame, then the new `PipeSpec.pipe`, then the match desugar `ds0`.
   `pipe` works on token words with a stack of open parentheses. Per parenthesis level it keeps the part already
   closed, the pending left operand, the current piece, the number of `)` owed for `<|`, and a small state
   (empty / atoms only / has an operator / just after `|>` / function part / other). A text with no token 52 or 53 is
   returned unchanged (`noPipe`), so every program accepted before desugars exactly as before.
4. Code: `Dsg.lean` `t30` (driver), `t40` (is there a pipeline token), `t34` (the loop), `t31` (token class), `t32`/`t33`
   (the `|>` swap, three in-place reversals in the output buffer), `t35`–`t38`. 10 new defs; C now has 391.
5. After the pass the tokens are ordinary ones, so the parser and `ParSpec.okTag` are unchanged.

## Proofs

- `PipeSound.lean`: `t34_sound` (the loop equals `PipeSpec.go`, and its output is at most twice the input),
  `t40_sound`, `t30_sound`, and `DsSpec.t10_sound` with its old statement (`t10 t ≠ [] → ds t = some (t10 t)`).
- `Lex2Sound.lean`, `LaySound.lean`: the two new table rows / the new branch.
- `MainTokWF.lean`: `TokLM` has a constructor for tokens 52/53. `DsTok.lean`: `frame_tokWF` now ends in `TokLP` (whole
  tokens plus pipeline tokens), `pipe_tokWF` removes them, `ds_tokWF` and `ds_id` keep their statements.
- No sorry, no new axiom, nothing under Spec/ touched. Headline theorem texts unchanged.

## What is trusted, in plain words

`LexSpec`, `LaySpec` and `DsSpec.ds` are specifications, and `PipeSpec.pipe` is now part of `ds`. The proofs say the
compiler does what `pipe` says. They do not say that `pipe` is Lean's meaning of the three notations: Lean's macro
expansion is not modelled. That part rests on reading Lean's declarations (table above) and on the probes below
against real Lean. This is the same standing as the other front-end widenings (Testing/TRUST.md).

## Narrower than Lean (Lean accepts, nano rejects)

- Mixing `<|`/`$` and `|>` in one term without parentheses: `x |> f <| y`, `f <| x |> g`.
- A left side of `<|`/`$` that is not a plain application of atoms (names, numerals, `[ ]`, parenthesized terms are
  fine as arguments; a parenthesized function `( f ) <| x` is not).
- `if`, `let`, `match` directly as the right side of `<|`/`$` or either side of `|>`.
- `$` followed by a line end (only `$` + space is the token).
- `|>.` (field pipeline) and `<|>` are not supported.

Lean rejects, nano rejects too (checked): an operator on the left of `<|` or the right of `|>` (Lean applies the whole
side), a missing operand, `$x`, `<| <|`.

## Tests against real Lean

- `widen_probe.py`: 42 pipe probes, including the three NN-9 texts (`w <| g ..`, `w $ g ..`, `g .. |> w`). A probe
  named `pipe: …` must be accepted by Lean and nano with the same output (new FAIL kind `NOT ACCEPTED`); `pipe reject`
  and `pipe narrow` follow the script's GAP / MEANING rules.
- `layout_probe.py`: 24 pipe probes (offside rule for arguments after a pipe, no-space rule, `|>` lines inside match
  arms).
- Not added: pipe forms in `fuzz_syntax.py`'s random generator.

## Regenerated

`self_S.lean`, `self_S_input.txt`, `B2.bin`/`B3.bin` (609692 → 631292 bytes), `native_arm/GA_arm.bin`
(614908 → 632656), `Nano/SelfHost/Cert` (82 → 84 files), `Nano/SelfHost/SrcLink`, `Nano/Expr/CData.lean`, `LeanC.lean`,
`generated.sha256`. `Nano/Tests/SelfInPath.lean` / `SelfInQuiet.lean`: indices of defs after `t16` moved by 10, the
push-free list has 253 entries, two new path lemmas for `t40`/`t30` on the empty input.

## Checks

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` on the final tree (4 cores, 15 GB), second run (builds cached from the
first): **no FAIL**.

| step | result |
|---|---|
| generated | PASS (228 inputs/outputs as recorded) |
| spec | PASS (Spec/ = FROZEN.sha256) |
| joint | PASS (8 finals, the 3 standard axioms); cold build in the first run: 683 s |
| leanchecker | PASS (847 s) |
| nocap | PASS |
| bridge | PASS (190 s). First run FAILED: bridge/lakefile.toml lists modules by name and lacked `PipeSpec`, `TokSplit`; added |
| close_e2e | PASS (16/16) (first run failed with bridge) |
| prelude | PASS |
| prelude_reexport | SKIP (no `leanexport` here) |
| arm | SKIP (no DeepMind ARM deps here; S5 must run it) |
| x86 | PASS (nano_theorem_x86 axioms, leanchecker, objdump, native fixpoints, image check) |
| rv | PASS (nano_theorem_rv axioms = pinned list; leanchecker); cold in the first run: 1423 s |
| root | PASS (full root build, CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness, review_axioms); cold: 1683 s |
| selfhost | PASS (RISC-V B3 = B2, ARM fixpoints, cross matrix, subset, ast) |
| fuzz_lean | PASS (widen_probe 121 probes on rv/arm/x86: 0 FAIL, 11 narrow; layout_probe 74 probes: 0 GAP) |
| fuzz_qemu, fuzz_j | PASS |
| mathlib | PASS (first run failed with bridge) |
| leanc | PASS (LeanC regenerates identically) |
| nk_lean | SKIP (not in this tree) |

Build time: the three new modules take 5.6 s of 2294 module-seconds in the cold Main build (0.25%); `Lex2Sound` 40 s
here against 42 s on the base commit on the same box. No same-box cold total for the base was measured (the 683 s is on
a 4-core box, not the ~450 s reference machine).

ARM closure (S5, `Main/lakefile-arm.toml`, globs `Nano.+`): touched files are `Nano/Lexer/{Lex2Spec, Lex2, Lex2Sound,
LaySpec, Lay, LaySound, TokSplit, PipeSpec, DsSpec, Dsg, DsSound, PipeSound, MainTokWF, DsTok}.lean`,
`Nano/Main/Compile.lean`, `Nano/Tests/{MainCert, MainWitness, SelfInPath, SelfInQuiet}.lean`, and the regenerated
`Nano/SelfHost/Cert/*`, `Nano/SelfHost/SrcLink/*`, `Nano/Expr/{CData, LeanC}.lean`, `native_arm/GA_arm.bin`.

## Left

- ARM=1 (JointCloseDM) and prelude_reexport not run here.
- The narrow cases above; pipe forms in the random syntax fuzzer.
- Rebase if `keep_round1_final-green` moves (it was still 52b8f82f at the final run). Other lexer/desugar branches
  will conflict in `Lex2.lean` `s4`, `opTable`, `Dsg.lean` `t10`, the generated files and `SelfInPath` indices.
