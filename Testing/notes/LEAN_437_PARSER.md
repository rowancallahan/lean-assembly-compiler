# From Lean 4.35.0-rc3 to 4.37.0: what changed for a program of nano
2027-01-01. nano describes one version of Lean. All proofs still compiled after the move, although two kinds of programs had got another meaning or none. So this list was made by
reading the differences of Lean's own source and by running the same programs in both versions (`Testing/nano/v2self/leandiff/two.py`).

## Changes that nano meets
| what | where in Lean | the program | 4.35.0-rc3 | 4.37.0 | in nano now |
|---|---|---|---|---|---|
| **the text of a doc comment begins directly after `/--` or `/-!`** | `Parser/Term.lean`, `docCommentOpen` | `/-- -- -/ def k .. := a + 65 /- /-`, then ` -/ def k .. := a + 66 -- -/` | `a + 66` | `a + 65` | as 4.37: it was a **wrong value** |
| the same | | `/-- -- x -/` alone on a line, then a def | error | accepted | accepted |
| `throws`, a fourth contract clause | `Parser/Command.lean`, `throwsClause` | `def k (throws : UInt64) ..` | accepted | error | refused everywhere: it was a wrong accept |
| two new words | the token table | `let declare_decidable_int_quantifiers := a; ..`, the same with `uint` | accepted | error | refused: it was a wrong accept |
| new names at the root | `names/gen_names.sh` | `def mixHash32 ..` | accepted | error | refused (the table made anew): it was a wrong accept |
| `enumToBitVec` is free again | `Elab/PreDefinition`, reserved endings | `def enumToBitVec ..` | error | accepted | still refused, on purpose: one rule less to change back |

## Read, and no change for nano
| file | what is different | why it does not matter |
|---|---|---|
| `Parser/Basic.lean` | one line: whitespace after a text with an escape | only inside other parsers (interpolated texts); texts with escapes agree in both versions. Whitespace, comments, numbers, characters, names, columns: **not changed** |
| `Parser/Do.lean` | `return` may take its value from a later line | nano has no `do` |
| `Parser/Module.lean`, `Types.lean`, `Extension.lean` | starting in the middle of a file; speed; aliases | no rule of the language |
| `Parser/Command.lean` | `variable` may be private | nano has no `variable` |
| `Elab/BuiltinTerm.lean` | a plain number takes the expected type itself and not a copy of it | the same results on the number programs below |
| `Elab/Extra.lean` | a list literal of 64 or more elements is cut into pieces by a new piece of code | same values. Lean cut them before, too: for such a def nano's term is not Lean's term, in both versions |
| `Elab/SyntheticMVars.lean` | a search for an instance is not repeated if nothing changed | speed |
| `Elab/Match.lean`, `PatternVar.lean`, `StructInst.lean`, `Declaration.lean` | warnings about deprecated names | no meaning |
| `Init/Prelude.lean`, `Init/Core.lean` | the instances for `∧` and `∨` are inlined otherwise; some functions are marked `noncomputable` | compiled code only; the definitions are the same |
| `Init/Data/UInt` | nothing | |
| `Parser/Level`, `Elab/Binders`, `BuiltinNotation`, `Structure`, `Inductive` | nothing | |

## Checked by running
* `leandiff/pairs.txt`: 32 small programs, each with its answer in both versions (comments, tabs, CR, words, texts, characters, numbers, precedence, `match` bars, columns, list literals).
* The 1,531 programs of the examples, kernels, probes and border cases: the same answer everywhere.
* `fuzz/doc_probe.py`: 185,653 texts after a doc opener, nano against 4.37: no wrong accept, no wrong value.
* `brute_names.py`: every name in Lean's source in every place that binds one: only the three new words.
