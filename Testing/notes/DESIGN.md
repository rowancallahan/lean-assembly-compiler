# DESIGN — index of the design notes

Current docs in this folder: STATUS.md (where things are), ROADMAP.md (owner's rules and plan), TRUST.md (what the
theorems rest on), MODEL_PROVENANCE.md (machine models; read by earlier release scripts (removed, ARCHIVE.md), so it stayed
here), CONSOLIDATION.md (size baseline + reorganization plan), ARCHIVE.md (removed pieces + recovery), CRUFT_SWEEP.md (consolidation phase, for owner review),
TRUST_READ.md (what a reader must trust, incl. the x86 section), FEATURE_BLOCKERS.md (language features blocking Lean programs), X86_PLAN.md / X86_STATUS.md (x86-64 on Kraken), TABLES.md (operator table), STRUCTURE_2.md (structure cleanups), SCALAR_FREE.md (heap release), ALIAS_BUG.md, FRONTNARROW.md, LAYOUT.md, ENUM_GADGET.md, PRELUDE_MATH.md, MODEL_PROVENANCE.md,
this file. Notes that exist only on branches (MEMORY_DESIGN, NANO_NARROWER, BOOK_SURVEY*, STRUCTURE_SURVEY_*, ABSTRACT_SURVEY, PROOF_AUDIT, LIB_SURVEY, ARM_KRAKEN_PLAN, GEN_EMIT_PROTO, REVIEW): ARCHIVE.md "Branch-only work". SIMPLIFY_AUDIT.md is not on green (branch keep_round1_simplify only). Testing/TRUST.md (outside this folder) is the
trust statement of the main theorem.

**Archive rule.** Everything else was moved, unchanged, to `archive/` (git keeps history: `git log --follow`). A comment
or note that cites `Testing/notes/X.md` now means `Testing/notes/archive/X.md` (same for the subfolders
`assess/`, `frontx/`, `lean435/`, `rvregen434/`). Archived notes describe the state at their own date; names of files,
modules and branches in them may be out of date. Where a note below and STATUS/TRUST disagree, STATUS/TRUST win.

## The main theorem and its trusted definitions (current)
| note | what |
|---|---|
| archive/FINAL_STATUS.md | integration log of keep_round1_final-green: what was merged, statement, hypotheses, trusted base, checks per merge (the source of STATUS.md) |
| archive/NANO_V2_SPEC_GUIDE.md | reader's guide to the trusted source-language definitions |
| archive/NANO_V2_REVIEW.md | owner review of the self-hosted compiler C: final theorems, caveats, axioms |
| archive/NANO_V2_MAIN.md | the end-to-end statement for C and its stage structure |
| archive/NANO_V2_AUDIT.md, NANO_V2_AUDIT_BUILD.md | soundness / loophole audit of the final statement |
| archive/SPEC.md, SPEC_DRAFT.md, SPEC_AUDIT.md, SPEC_ARM.md | `Implements1` clause by clause; the agreed top-level draft; spec vacuity audit; ARM machines in Spec/ |
| archive/HALT.md, HALT_INVENTORY.md | the machine stops at the return address (owner-approved Spec change) |
| archive/SEPARATION.md | distinct byte lists denote distinct values (`bool_sep`, `EmittedModel.sep`) |
| archive/G5_DESIGN.md | non-tail self-recursion on fuel (trusted `Sem` / `pApp` / `emitSelf` / `defOk` extensions) |
| FRONTNARROW.md | front-end widenings (hex numerals, CR LF; ascription and comparisons stopped): spec, C, proofs, probes |
| LAYOUT.md | Lean's offside rules in nano: `LaySpec.layOk`, C's check `l10` (`l10_eq`), the gates in `mC` / `genNano` / `emitXs`, probes |
| archive/IR_STRONG.md, OUTCOME_CONTRACT.md | strengthened `CompileCorrectL` and the chaining adapter; ok/cap/room contract |
| archive/NANO_LEAN.md | `nano_correct_lean` (Lean's declarations = emitted ones) |
| archive/REVIEW_TRUST.md | external review: self-hosting trust |

## Bridge to con-leche (`Denotes`) and the checker-free close
| note | what |
|---|---|
| archive/DENOTES_SPIKE.md, DENOTES_GENERAL.md | can `Ev` be bridged to `Denotes`; the ∀-program bridge theorem |
| archive/EXPR.md | the Expr side channel (design, results, proof) |
| archive/CLOSE_B.md, CLOSE_B_ITE.md, CLOSE_B_LOOPS.md, CLOSE_PORT.md, CLOSE_B_ITE.patch | removing the per-program con-leche run |
| archive/FULLOK.md, PROGCK_PREFIX.md | FullOk at large fuels; prefix tables out of ProgCk |
| archive/NokAxioms.lean | axiom print of `nok_complete'` |
| archive/CONLECHE_KNOT.md, CONLECHE_KERNEL_GAP.md, MIXHASH.md, MIXHASH_PORT.md | con-leche core design notes and gaps |

## The self-hosted compiler C (nano v2), by stage
| note | what |
|---|---|
| archive/NANO_V2.md, NANO_V2_SPEC.md, NANO_V2_SRC.md, NANO_V2_CHECKPOINT.md | the plan, frozen interfaces, the compiler as nano source |
| archive/NANO_V2_IR.md | frozen intermediate formats |
| archive/NANO_V2_PARINV_DESIGN.md, NANO_V2_ASTRA*.md, NANO_V2_ASTRA*.lean, NANO_V2_SKELETONS*.lean | parser invariant design; Astra advice rounds and their skeletons |
| archive/NANO_V2_OWN.md | ownership stage |
| archive/NANO_V2_CG.md, NANO_V2_BACKEND.md | code generator |
| archive/NANO_V2_ARM.md, NATIVE_ARM_*.md, ARM_FAST.md, BACKEND_GROWTH.md | ARM back ends (rv2arm, native A64, DeepMind / Sail lifting) |
| archive/NANO_SUBSET.md, SYNTAX_EXP.md | nano vs Lean boundary cases; growing the syntax |
| archive/NANO_V2_REORG.md, NANO_V2_DEADCODE.md, CLEANUP_PLAN.md, CODE_SIZE.md | earlier reorganization / dead code / size reports (old names) |
| archive/NANO_V2_STATUS.md, NANO_V2_SPRINT.md, NANO_V2_ROUND5.md, NANO_V2_ROUND6.md | nano v2 status and rounds (2026-11-19) |
| archive/NANO*.md (NANO, NANO_CLOSE, NANO_ELAB, NANO_INT, NANO_MANIFEST, NANO_PARSE_S3; NANO_MVP, NANO_PARSE, NANO_PROOF, NANO_S3) | nano v1 |

## Compiler #1 (the "store": Lean → RISC-V), IR, front ends
| note | what |
|---|---|
| archive/MACH.md, STEPS.md, LOOPS.md, ARRAYS.md, CALLS.md, PIPE.md, OPT.md | middle layer, step lemmas, loops, arrays, calls, list front end, optimiser |
| archive/IR_DESIGN.md, IR_S3.md, IR_C_ORACLE.md, S3_CALCULUS.md, S3_IMPL1.md, S3_REC.md | shared IR and the S3 calculus |
| archive/frontx/, TINYSELF.md, TINYSELF2.md, SELFHOST_DEPTH.md, PERF_NAMES.md | automatic front end, early self-hosting probes |
| archive/DETAILS.md, AGENT_OVERVIEW.md | compiler #1 era overviews (2026-11-14/15) |

## Targets, surveys, fuzzing, benchmarks
| note | what |
|---|---|
| archive/CONLECHE_*.md, LEANSVG_*.md, LEANZIP_*.md, ZIPSVG_S1.md, SVG_S2.md, TARGETS_ASSESSMENT.md, BLOCKER_YIELD.md, assess/ | target programs and what blocks them |
| archive/BOOK_*.md | "Functional Programming in Lean" survey (BOOK_SURVEY, _2 are branch-only: ARCHIVE.md) |
| archive/FUZZ*.md, SHIM_FUZZ.md | differential testing |
| archive/BENCH.md, BENCH_FRONTX.md | instruction counts |
| archive/COMPCERT_MINING.md | ideas from CompCert |

## Toolchain, models, builds, process
| note | what |
|---|---|
| archive/BRANCHES.md, lean435/, RV_REGEN_434.md, rvregen434/ | Lean versions per branch; rc3 migration rounds; RV model regeneration data |
| archive/BUILD_PROFILE.md, BUILD_CACHE_TEST.md, EXPERIMENTS.md | build timing (Lean 4.29 era), cache, experiments |
| archive/CHANGELOG.md, SESSION_SUMMARY.md, HARVEST.md, INDEX.md | dated logs and the harvest index |
