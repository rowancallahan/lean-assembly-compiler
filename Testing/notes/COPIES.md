# Hand-made copies of nano's stages and rules under Testing/

2026-12-30.  Three copies had become old without a quick test noticing: `compiled/` (freed lists), `TextFast.lean` (texts), `semrun.lean` (number check, layout check, a `let`
ended by a line break).  So: a new copy needs a theorem that it equals the original, or a gate step that compares; and a line here.
Found with a search for "copy", "same as" and the names of the stages; a copy that says neither may be missing.

| copy | of | who notices a change |
|---|---|---|
| `trialexport/TextFast.lean` | layout scan `LaySpec.go`, the lexer in chunks | theorem; proofgen, step "build" |
| `trialexport/compiled/{Mk,CE,CE70,CEarm}.lean` | order and arguments of the stages | theorems; proofgen, step "the stages of nano" |
| `trialexport/compiled/CEx86.lean` | the same for x86-64 | theorems; the x86 step (`stages.sh .. x86`), before that only `code.sh x86` |
| `nattrial/CapEv.lean` | `Nano/Expr/Correct.lean`, generated | main_checks compares it with a new one; proofgen |
| `nattrial/NatLemmas.lean`, `trialexport/{Companion,ProofLemmas}.lean` | the form of the headline statements | the proofs; proofgen and `join/` |
| `nano/memory/rules.lean` | ownership rules `OwnSpec`, with switches | `share.py` asserts the same answers (main_checks) |
| `nano/v2self/fuzz/owndiff.py`, `erase` | how the ownership stage writes frees | regress `owndiff` |
| `nano/v2self/fuzz/semrun_batch.lean`, `prog` | the reference stages | theorem `prog_pOf` (it gives `NanoMain.pOf`); every step that runs it |
| `nano/v2self/cg_map.lean`, `loop` | the generator's main loop `C.g39` | theorem `loop_eq`; regress `cg_map` |
| `denotes_real/TinyG.lean`, `denotes_real/genl/*.lean` | the prelude's text | main_checks `prelude` (sha256 pins) and `prelude_reexport`; the pins of genl are its committed `.ndjson` files, nothing compares them with the prelude |
| `nano/why/why.lean.in` | the order of the stages | `why/test.py`: `accepted` exactly when the compiler accepts, on all pools |
| `Nano/Codegen/GenArm.lean` | a second code generator, no proof, lists of one size | `test_jarm.sh`; it stops with -2 where nano goes on |

Weak: `rules.lean`, `erase`, `why` and `GenArm.lean` are compared on programs only.
