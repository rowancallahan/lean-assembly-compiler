# Nano

The self-hosted nano compiler C and everything it is built and proved on (Lean 4.35.0-rc3). One folder per compiler
stage, code and proof together. Start at `Main/REVIEW.lean` (RISC-V + self-hosting theorems) and `../Main/Joint.lean`
(the headline).

Kinds: **code** (runs / gets compiled), **spec** (reference definitions the statements use), **proof**, **generated**,
**test**. Every code and spec file is named below; everything else in a stage folder is proof.

| folder | stage / role | code | spec | the rest |
|---|---|---|---|---|
| `Lexer/` | layout check (`l10`, the driver's gate), bytes → tokens (`s10`), desugar and def-name check (`t10`, `j10`) | `Lay.lean`, `Lex2.lean`, `Dsg.lean`, `NameC.lean`, `NameTab.lean` | `LaySpec.lean`, `Lex2Spec.lean`, `NlSpec.lean`, `DsSpec.lean`, `NameSpec.lean`, `NameData.lean` | proof (`Lex2Sound`, `DsSound`, `NameSound`, `LaySound*`, …) |
| `Parser/` | tokens → AST (`y16`), numerals (`u10`) | `Par1.lean`, `NumC.lean` | `ParSpec.lean`, `NumSpec.lean` | proof (ParRun*, ParInv*, NumP*, …) |
| `Ownership/` | linearity check, writes the frees (`o41`) | `Own.lean`, `Erase.lean`, `Drop.lean` | `OwnSpec.lean` | proof (OwnP*, OwnWF; SelfHost/Bridge: Erase*, Drop*) |
| `Codegen/` | AST → words (`g41`); native ARM (`GenArm`); J→AArch64 translator `e64` (`JArm`, `JArmTop`; proved in the native ARM release theorem) | `Gen.lean`, `GenArm.lean`, `JArm.lean`, `JArmTop.lean` | — | proof (GenTop, GenRef, GenWidth, …) |
| `Expr/` | the Expr side channel: `emitXs`, `Ev`, `NoCap`; nano programs E (emitter) and D (decoder) | `Emit.lean`, `Dec.lean` | `ExprSpec.lean`, `Eval.lean`, `DecSpec.lean`, `Entry.lean`, `EntrySrc.lean` | generated (`CData`, `LeanC`, `EmitStr`, `DecStr`); proof (`Correct`, `Chk`, `EvalEmit`, …; `AcceptP`: the compiler accepts ⇒ `emitXs` succeeds, Testing/notes/ACCEPT.md) |
| `Run/` | Gen's code on the abstract machine J; RISC-V / ARM targets (x86-64 is outside Nano: `Testing/x86/`); capacity, work bound | — | — | proof, 131 files; 13 of them define the work bound `Msp` behind `memoryNeeded` and are therefore read with the statement (`Run/README.md`, "Files inside the statement") |
| `SelfHost/` | C's own text: certificate, source link, bridge lemmas | — | — | generated (`Cert/` except Rules/Tac/Asm/OutSpec, `SrcLink/` except SrcLink.lean, `CertArm/Src.lean`); proof (`Bridge/`, Cert Rules/Tac/Asm/OutSpec) |
| `Main/` | prelude, chaining, `Sem`, top theorems, `REVIEW.lean` | `Prelude.lean`, `Chain.lean` | `SemCore.lean` (`Sem`, `κC`), `Compile.lean` (`pOf`, `compileC`) | proof (`TopOn`, `RvTop`, `SelfC`, …); `REVIEW.lean` lists the theorems |
| `Tests/` | non-vacuity witnesses, `#guard` checks | — | — | test |
| `Base/` | machine interface, RISC-V step lemmas, nano v2 small back end, the binary-operator table | `V2/Lang.lean`, `V2/Gen.lean` | `OpTab.lean`, `CmpTab.lean` (data: one row per operator / comparison; read by `Sem` and `emitXs`, so part of the statement; the parser spec `ParSpec.opInfo` is its own literal table, proved to agree by `MainTyP.opInfo_tab`) | proof (`Base/README.md`) |
| `Lib/` | math library for nano programs (prepended as source; Testing/notes/PRELUDE_MATH.md) | `Math.lean` | — | proof (`MathProof.lean`: each def = Lean's own) |

| kind | files | lines |
|---|--:|--:|
| code | 16 | 6,412 |
| spec | 13 | 2,659 |
| proof | 344 | 93,260 |
| generated | 195 | 18,916 |
| test | 10 | 1,165 |
| total | 578 | 122,412 |

The table is an older count; the per-kind split was not re-measured. Total now (`git ls-files 'Nano/*.lean'`,
2026-12-10): 582 files, 123,442 lines.

Module = path (`Nano.Parser.ParInv`); namespaces are older than the layout (`NanoMain`, `ParSpec`, `Templates`, `Cert`,
`SrcGen`, …). Generated files (Cert, SrcLink, CertArm/Src, Expr/{CData,LeanC,EmitStr,DecStr}): never hand-edit;
`Testing/scripts/generated.py --list`.
