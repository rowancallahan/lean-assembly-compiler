# Nano/Lexer: layout check, lexer and desugaring (stage 1): code, specifications, soundness

| file | contents |
|---|---|
| `Lex2.lean`, `Dsg.lean` | the code: the lexer loop `s9` and the raw lexer `s43` (trivia scanners s11–s15), and the desugar stage `t10` = `t80` + the def-name check `j10`, `t80` = `t54 (t58 (t50 t))` (`t50`: scope frame, pipeline pass `t30`, condition stage `t41`, `match` desugar `t20`; `t58`, `t54`: fuel-loop clauses) |
| `Lay.lean` | the code: the layout scan `l28` on the raw source (verdict `l10`, and the byte offsets where the body of a `let` without `;` starts), and the lexer `s10` (the raw lexer, or `s9` putting a `;` token at those offsets) |
| `Lex2Spec.lean` | `LexSpec.Lexes x t`: `x` lexes to token words `t` (maximal munch; `isW`, `isD`, `opTable`, `kwTable`, `le8`), independent of the lexer's code (trusted) |
| `Lex2Sound.lean` | `s9_sound` (loop invariant, against `LexesS`), `s43_sound`: `s43 x = t`, `t ≠ []`, `x.length < 2^32` ⇒ `Lexes x t` |
| `NlSpec.lean` | `LexSpec.LexesN x t`: the lexer's specification with newline-separated `let` (trusted): `Lexes` when the token words have as many `;` as `let` (`bal`), else `LexesS`: `Lexes` with a `;` token before the token at each offset of `LaySpec.sites x` |
| `NlSound.lean` | `s10_sound`: `s10 x = t`, `t ≠ []`, `x.length < 2^31` ⇒ `LexesN x t`; `s10_len`; `lexS_sound` (the computed `lexS`) |
| `ParTokWF.lean` | `TokWF ts` (= `∃ toks, TokL ts toks`): token-buffer well-formedness, hypothesis of `ParInv.ParserSound`; `tokens_of` |
| `MainTokWF.lean` | `lexes_tokWF : Lexes x ts → TokLM ts`, `lexesN_tokWF` (the same for `LexesN`). `TokLM` = a token buffer that may still hold the lexer's scope markers and pipeline tokens (52, 53); it is not yet `TokWF` |
| `DsSpec.lean` | `DsSpec.ds` (= `dsM`: scope frame, `PipeSpec.pipe`, `ds0` (match); then `dsS`: step clause first, then `dsW`: wildcards in fuel clauses; Testing/notes/FE_FUEL.md), `LexesD` (= `LexesN` then `ds`): the specification of the desugaring (trusted; used by `pOf`); the stage order is in its header |
| `TokSplit.lean` | `splitTok`, `identTok`, `MATCH`, `WITH`: the first token of a token-word list (shared by `DsSpec` and `PipeSpec`) |
| `PipeSpec.lean` | `PipeSpec.pipe`: the pipeline sugar `f a <| x`, `f a $ x`, `x |> f a` rewritten to `f a ( x )` on token words (trusted, part of `ds`; Testing/notes/FE_PIPE.md) |
| `PipeSound.lean` | `t34_sound` (the pass's loop against `PipeSpec.go`), `t30_sound`, and `t50_sound`: `t.length < 2^24`, `t50 t ≠ []` ⇒ `dsM t = some (t50 t)` |
| `DsSound.lean` | the parts of `t50_sound` (`t20_sound`, `t19_sound`, `t16_sound`) |
| `SwapSound.lean` | `t58_sound`: the clause-order step of fuel loops, `t58 t ≠ []` ⇒ `dsS t = some (t58 t)`; `dsS_len` |
| `WildSound.lean` | `t54_sound`: the wildcard step of fuel clauses meets `dsW`; `t80_sound` (⇒ `dsN t = some (t80 t)`), `t10_sound`: `t.length < 2^24`, `t10 t ≠ []` ⇒ `ds t = some (t10 t)` |
| `DsTok.lean` | `ds_tokWF`: `TokLM ts`, `ds ts = some ts'` ⇒ `TokWF ts'` and `ts'.length < 2^24`. `TokWF` holds only after the desugar, which removes the scope markers (`frame_tokWF`, to `TokLP`) and the pipeline tokens (`pipe_tokWF`) |
| `NameSpec.lean`, `NameData.lean` | `NameSpec.namesOk`: no def is named like a root name of Lean (`rootNames`, generated from the pinned toolchain by Testing/nano/v2self/names/gen_names.sh); `keep` is the last step of `DsSpec.ds` (trusted) |
| `NameC.lean`, `NameTab.lean` | the code: the def-name check `j10` (called by `t10`) and its table of 21-bit name hashes `j9`, `j5` (generated) |
| `NameSound.lean`, `NameTabP.lean` | `j10_sound : j10 x = 1 → namesOk x` (one direction: a hash collision, 0.06% of other names, and every name `inst` + capital letter, only rejects); `j9_root` (generated, kernel-evaluated) |
| `LaySpec.lean` | Lean's layout (offside) rules on the raw source: the specification `LaySpec.layOk`, and `LaySpec.sites` (the offsets where the body of a `let` without `;` starts) (trusted) |
| `LaySound1.lean` … `LaySound3.lean`, `LaySoundNl.lean`, `LaySound.lean` | `l28_eq : C.l28 x = sites x (as words) ++ [bv (layOk x)]` and `l10_eq : C.l10 x = bv (LaySpec.layOk x)` for `x.length + 8 < 2^32`; the scan `l9_eq` is a table "byte → case lemma" (`step_nl`, `step_op`, `step_doc`, …) over `Next` (induction hypothesis) and `At` (where the scan is) |

## Number blocks (Dsg def names, lexer token tags)

Each stage owns a block, so parallel branches do not pick the same numbers; take new ones from "next free" and
extend this table in the same commit.  `LexSpec.tags_distinct` (Lex2Spec.lean) fails the build on a reused tag.

| stage | Dsg defs | token tags |
|---|---|---|
| base lexer, frame, match (`t20`) | t0–t22 | 1–47, 48–51 scope markers (5 number, 14 name) |
| conditions (`t41`, compare) | t23–t28, t41–t44, t70–t72 | 60–66 |
| pipeline (`t30`, fepipe) | t30–t40 | 52, 53 |
| fuel loops (`t50`–`t58`, fefuel; `t50` is the frame–pipe–conditions–match chain) | t50–t58 | – |
| match forms (fematch) | t60–t67 | – |
| def names (strictgaps; `j1`–`j10` in NameC / NameTab) | t80 | – |
| next free | t81– | 54–59, 67–89 (90–99: lexer-internal kinds) |

`Lex2.lean`, `Lay.lean`, `NameTab.lean`, `NameC.lean`, `Dsg.lean` are hash-pinned generator inputs (the compiler's own source).

Where it sits: the gate and the first two stages of the driver (Nano/Main/SemDefs.lean)

    mC x = if C.l10 x == 1 then C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []

`l10` is the layout gate, `s10` the lexer, `t10` the desugar. `Nano/Main/TopOn.lean` uses `s10_sound`, `t10_sound`,
`lexesN_tokWF` and `ds_tokWF`. `l10_eq` is a stand-alone agreement result: no theorem outside this folder uses it;
`l28_eq` (the offsets) is used by `s10_sound`.

Decisions: the lexer spec is a relation, one token per `step` (not a second lexer), so soundness is the only direction
needed; keyword/operator tag facts (`op_tags`, `kw_tags`, `and255'`) are closed by `decide` over the tables.

Guarantee: soundness only for the lexer and the desugar (no completeness: an input the code rejects, `s10 x = []` or
`t10 t = []`, is outside the theorems). The layout result is an equality with the spec.

Limits:
* `s10_sound` assumes inputs shorter than 2^32 bytes; `l10_eq` assumes `x.length + 8 < 2^32`.
* The lexer loop `s9` has fuel 2^24 (Lex2.lean, `s10`); when the fuel runs out it returns the empty buffer. So a text
  that needs more than 2^24 lexer steps is rejected.
* `t10_sound` assumes fewer than 2^24 token words.

Check: `lake build Nano.Lexer.Lex2Sound Nano.Lexer.DsTok Nano.Lexer.LaySound` (`DsTok` imports `WildSound`, which imports
`SwapSound` and `PipeSound` (which imports `DsSound`), and `MainTokWF`).

Adding a token, a numeral form or a layout rule: the checklist in Testing/notes/FE_SPEED.md.

Trivia (Testing/notes/archive/SYNTAX_EXP.md "Reject rules"): dash-dash lines; nested block comments; doc comments with
Lean's whitespace skip after the opener (`docWs`); `@[inline|reducible|simp|noinline|specialize, …]` (`attrEnd`, `attrNames`); `private`; each modifier only
where Lean's `declModifiers` allows it (`declNext`), a module doc only before a command (`cmdNext`). Scope lines
`namespace N`/`section`/`end [N]` (`scopeLine`, `nsName`) become marker tokens (48-51) that `DsSpec.frame` (stage `t10`,
Nano/Lexer/Dsg.lean `t16`/`t19`) allows around the whole program; an unnamed `section` … `end` also between two definitions (`DsSpec.bnd`: the next
word is `def`, a marker or the end; Testing/notes/FE_TRIVIA.md); `open` is rejected. The compiler's own source
stays in the bootstrap subset (`Testing/scripts/subset_check.sh`); comments are allowed there.
