# Nano/Lexer: layout check, lexer and desugaring (stage 1): code, specifications, soundness

| file | contents |
|---|---|
| `Lex2.lean`, `Dsg.lean` | the code: lexer `s10` (trivia scanners s11–s15) and the `match` desugar stage `t10` |
| `Lay.lean` | the code: the layout check `l10` on the raw source |
| `Lex2Spec.lean` | `LexSpec.Lexes x t`: `x` lexes to token words `t` (maximal munch; `isW`, `isD`, `opTable`, `kwTable`, `le8`), independent of the lexer's code (trusted) |
| `Lex2Sound.lean` | `s9_sound` (loop invariant), `s10_sound`: `s10 x = t`, `t ≠ []`, `x.length < 2^32` ⇒ `Lexes x t` |
| `ParTokWF.lean` | `TokWF ts` (= `∃ toks, TokL ts toks`): token-buffer well-formedness, hypothesis of `ParInv.ParserSound`; `tokens_of` |
| `MainTokWF.lean` | `lexes_tokWF : Lexes x ts → TokLM ts`. `TokLM` = a token buffer that may still hold the lexer's scope markers; it is not yet `TokWF` |
| `DsSpec.lean` | `DsSpec.ds`, `LexesD` (= `Lexes` then `ds`): the specification of the desugaring (trusted; used by `pOf`) |
| `DsSound.lean` | `t10_sound`: `t.length < 2^24`, `t10 t ≠ []` ⇒ `ds t = some (t10 t)` |
| `NameSpec.lean`, `NameData.lean` | `NameSpec.namesOk`: no def is named like a root name of Lean (`rootNames`, generated from the pinned toolchain by Testing/nano/v2self/names/gen_names.sh); `keep` is the last step of `DsSpec.ds` (trusted) |
| `NameC.lean`, `NameTab.lean` | the code: the def-name check `j10` (called by `t10`) and its table of name hashes `j9` (generated) |
| `NameSound.lean`, `NameTabP.lean` | `j10_sound : j10 x = 1 → namesOk x` (one direction: a hash collision, and every name `inst` + capital letter, only rejects); `j9_root` (generated, kernel-evaluated) |
| `DsTok.lean` | `ds_tokWF`: `TokLM ts`, `ds ts = some ts'` ⇒ `TokWF ts'` and `ts'.length < 2^24`. `TokWF` holds only after the desugar, which removes the scope markers |
| `LaySpec.lean` | Lean's layout (offside) rules on the raw source: the specification `LaySpec.layOk` (trusted) |
| `LaySound1.lean` … `LaySound3.lean`, `LaySound.lean` | `l10_eq : C.l10 x = bv (LaySpec.layOk x)` for `x.length + 8 < 2^32`; the scan `l9_eq` is a table "byte → case lemma" (`step_nl`, `step_op`, `step_doc`, …) over `Next` (induction hypothesis) and `At` (where the scan is) |

`Lex2.lean`, `Lay.lean`, `NameTab.lean`, `NameC.lean`, `Dsg.lean` are hash-pinned generator inputs (the compiler's own source).

Where it sits: the gate and the first two stages of the driver (Nano/Main/Sem.lean)

    mC x = if C.l10 x == 1 then C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []

`l10` is the layout gate, `s10` the lexer, `t10` the desugar. `Nano/Main/TopOn.lean` uses `s10_sound`, `t10_sound`,
`lexes_tokWF` and `ds_tokWF`. `l10_eq` is a stand-alone agreement result: no theorem outside this folder uses it.

Decisions: the lexer spec is a relation, one token per `step` (not a second lexer), so soundness is the only direction
needed; keyword/operator tag facts (`op_tags`, `kw_tags`, `and255'`) are closed by `decide` over the tables.

Guarantee: soundness only for the lexer and the desugar (no completeness: an input the code rejects, `s10 x = []` or
`t10 t = []`, is outside the theorems). The layout result is an equality with the spec.

Limits:
* `s10_sound` assumes inputs shorter than 2^32 bytes; `l10_eq` assumes `x.length + 8 < 2^32`.
* The lexer loop `s9` has fuel 2^24 (Lex2.lean, `s10`); when the fuel runs out it returns the empty buffer. So a text
  that needs more than 2^24 lexer steps is rejected.
* `t10_sound` assumes fewer than 2^24 token words.

Check: `lake build Nano.Lexer.Lex2Sound Nano.Lexer.DsTok Nano.Lexer.LaySound` (`DsTok` imports `DsSound` and
`MainTokWF`).

Adding a token, a numeral form or a layout rule: the checklist in Testing/notes/FE_SPEED.md.

Trivia (Testing/notes/archive/SYNTAX_EXP.md "Reject rules"): dash-dash lines; nested block comments; doc comments with
Lean's whitespace skip after the opener (`docWs`); `@[inline|reducible, …]` (`attrEnd`); `private`; each modifier only
where Lean's `declModifiers` allows it (`declNext`), a module doc only before a command (`cmdNext`). Scope lines
`namespace N`/`section`/`end [N]` (`scopeLine`, `nsName`) become marker tokens (48-51) that `DsSpec.frame` (stage `t10`,
Nano/Lexer/Dsg.lean `t16`/`t19`) allows only around the whole program; `open` is rejected. The compiler's own source
stays in the bootstrap subset (`Testing/scripts/subset_check.sh`); comments are allowed there.
