# Nano

The self-hosted nano compiler C and everything it is built and proved on (Lean 4.35.0-rc3). One folder per compiler
stage, code and proof together. Start at `Main/REVIEW.lean` (RISC-V + self-hosting theorems) and `../Main/Joint.lean`
(the headline).

| folder | stage / role | entry points |
|---|---|---|
| `Lexer/` | bytes → tokens (`s10`), spec `Lex2Spec`, soundness | `Lex2.lean` (code), `Lex2Sound.lean` |
| `Parser/` | tokens → AST (`y16`), grammar `ParSpec`, proof in layers ParRun / ParInv | `Par1.lean`, `ParSpec.lean`, `ParInv.lean` |
| `Ownership/` | linearity check (`o41`), `OwnSpec`, `own_stage` | `Own.lean`, `OwnSpec.lean`, `OwnStage.lean` |
| `Codegen/` | AST → machine words (`g41`), soundness on success; native ARM generator `GenArm` | `Gen.lean`, `GenTop.lean` |
| `Expr/` | the Expr side channel: `emitXs`, `Ev`, `NoCap`, `eval_emit`, `entrySrc` (statement words of the headline) | `ExprSpec.lean`, `Correct.lean`, `Entry.lean`, `EntrySrc.lean` |
| `Run/` | Gen's code on the abstract machine J; RISC-V / ARM targets; capacity and work bound | `Run/README.md` |
| `SelfHost/` | generated certificate (`Cert`) and source link (`SrcLink`) for C's own text; hand-written bridge lemmas (`Bridge/`) | `Cert/All.lean` (`sem_C`) |
| `Main/` | `Prelude`, driver, `Sem`, top theorems, `REVIEW.lean` | `TopOn.lean`, `RvTop.lean`, `REVIEW.lean` |
| `Tests/` | non-vacuity witnesses and `#guard` checks | |
| `Base/` | support the headline proofs need: machine interface, RISC-V step lemmas, nano V2 enc/sim | `Base/README.md` |

Module = path (`Nano.Parser.ParInv`); namespaces are older than the layout (`NanoMain`, `ParSpec`, `Templates`, `Cert`,
`SrcGen`, …). Generated files (Cert, SrcLink, CertArm/Src, Expr/{CData,LeanC,EmitStr,DecStr}): never hand-edit;
`Testing/scripts/generated.py --list`.
