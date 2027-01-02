# Nano/Ownership: linearity check on buffers (stage 3)

## Contents
| file(s) | what |
|---|---|
| `Own.lean` | **code**: the ownership stage `o41` in the nano subset (was `C/Own`) |
| `OwnSpec.lean` | spec `OwnSpec.progOk`: buffers are affine, borrowed only by `bsize`/`bget`/read-only params |
| `OwnSelf.lean` | the walk of a loop's step arm also passes in the self-free view (`chk_view`), used by the bridge |
| `OwnWF.lean` | well-formedness of parser output for the stage proof |
| `MainKeep.lean` | static facts of the walk: it kills only owned (kind 1) slots (`Keep`); tagged entries carry their slot's kind (`TagsOK`) |
| `OwnPBase`, `OwnPLoops`, `OwnPFrame`, `OwnPNode`, `OwnPRoot`, `OwnPProg` | the proof of the walk, by topic (the former `OwnP0` … `OwnP30`, marked `[OwnPn]` inside) |
| `OwnStage.lean` | `own_stage`: o41 accepts ⇒ `NanoMain.LinearK` (`Nano/Main/Sem.lean`: `progOk` with all kinds ≤ 2) |

## Role
Between `Nano/Parser` (AST) and `Nano/Codegen`; passes the AST through or rejects. Guarantees Codegen/Run may treat buffer updates as in-place (the machine proofs assume `LinearK`). Notes: `Testing/notes/archive/NANO_V2_OWN.md`.

## Decisions
Checks a spec relation rather than a type system, so soundness is one theorem (`own_stage`, from `o41_sound`).
The size bounds `Bnd` it assumes are proved from the parser width cap in `Nano/Main/ParCapBnd.lean` (`bndStage`).
Non-vacuity examples are in `Nano/Tests/OwnNV.lean`.

## Check
`lake build Nano.Ownership.OwnStage`.

## Limits
Sound, not complete: it may reject linear programs it cannot see are linear. Capacity limits and details:
`Nano/Ownership/README.md`.
