# FIXDOCS: stale and wrong documentation fixed after the review (2026-12-10)

Branch `keep_round1_fixdocs`, base `keep_round1_reviews` @ 85425ee1. Input: the 17 notes in `Testing/notes/review/`.
Comments and markdown only: no Lean code, statement, name or script logic changed.

## Checks run
- A script strips comments from every changed `.lean` file and compares the rest with the base commit (whitespace
  ignored); for `.sh` / `.py` / `.toml` it compares all non-`#` lines. Result: no difference. 3 `.lean` files gained one
  header line (`Arm/apc/Apc/Flags.lean`, `Testing/x86/X86K/M1.lean`, `KProbe.lean`); every other edited `.lean` file
  keeps its line count, so cited line numbers stay valid.
- `Testing/scripts/generated.py --check`: 222 inputs/outputs as recorded (no generated file or generator input touched).
- `cd Main && lake build Joint JointLean` on Lean 4.35.0-rc3: "Build completed successfully (976 jobs)", 0 errors (run after the last `.lean` edit).
- Not run: root build (needs the Sail RV model), ARM and x86 builds (need DeepMind / Kraken checkouts), bridge standalone
  build, `main_checks.sh`. Comment-only edits under `Arm/`, `Testing/x86/`, `Nano/Base/Riscv`, `Nano/Run` (target files),
  `Nano/SelfHost`, `Nano/Tests` and most of `Nano/Parser` are outside the `Joint` closure and were NOT compiled here.

## What was fixed (by area; finding ids are the review notes' own)
- **The six named items.**
  - `Testing/TRUST.md` LAYOUT: states what is in the headline closure (`emitXs` runs the spec check `LaySpec.layOk`;
    C gates on `C.l10 x == 1`) and what is not (`l10_eq` / `l10_sound` are proved, no theorem outside `Nano/Lexer`
    uses them). Same in `Testing/notes/TRUST.md` and `Nano/Lexer/README.md`.
  - `OwnSpec.lean:20-21`, `ALIAS_BUG.md`, Ownership README: `f b b` is rejected when at least one of the two
    parameters is owned, accepted when both are read-only (checked in `ok1` / `finC` / `finB`).
  - README MAP: the machine half holds only if `out` fits the output block (Main/Joint.lean:318-319); also the
    RISC-V instance is not applied in Lean, `PreludeOk` is a run not a theorem, no `SetTheory` instance, `returnAbsent`.
  - `Nano/Run/README.md`: 13 Run files are in the statement closure (`memoryNeeded` = `Msp`), listed with the chain.
  - `OpTab` / `CmpTab` are read by `Sem` (SemCore.lean:37-38, :80) and by `emitXs`: stated in both TRUST docs, a
    banner in TRUST_READ.md, the top README, and the headers of OpTab, CmpTab, SemCore.
  - Stale path references: fixed wherever the target could be verified (notes moved to `Testing/notes/archive/`, old
    folder names `Proof/…`, `Machine/…`, `Nano/V2/…`, `C/GenArm.lean`). In the `nano_theorem` docstring (Main/Joint.lean)
    the four dead cites were fixed in comment text only; `Testing/notes/REVIEW.md` exists nowhere, so those two cites
    now point to `Testing/TRUST.md`. Joint.lean keeps 339 lines.
- **False "UNPROVEN / DRAFT / WIP / to do" claims removed after checking the proofs exist:** `Codegen/JArm.lean`,
  `JArmTop.lean`, `Run/ArmEnc.lean`, `JArmStep.lean`, `NatTarget.lean`, `Base/Riscv/Back/Halt.lean`, `V2/Lang.lean`,
  `bridge/ModelExists2.lean`, `Transfer.lean`, `Close/FullPdIt.lean`, `FullOkMain.lean`, `SelfHost/Bridge/MainTy.lean`,
  `Parser/ParInv.lean`, `ParInvAtom.lean`.
- **Headers naming things that do not exist** (lemmas, files, modules): about 90 `.lean` headers across Parser, Run,
  bridge, Base, Expr, SelfHost, Arm (details in each review note's section 1; e.g. `CloseOk`, `Completes`, `StashOK`,
  `JT.sim_star`, `call_liveA`, `Fin2`/`Fin3`, `Bridge.General`, `expr_rv`).
- **Wrong counts:** `J` has 15 constructors / `StepLaws` 15 fields; `EmitCl` 15 obligations; `X86Sem` 20 block facts +
  `map`, `ram`; 7 `preludeX` theorems; file/line tables of bridge, Close, Gen, Parser, Base, Run, Arm re-measured
  (`wc -l`); TABLES.md: a new operator touches 26 hand-edited files (29 with x86), 9 places inside OpTab.lean.
- **READMEs rewritten to the current tree:** `Nano/Main`, `Nano/Ownership`, `Nano/Lexer`, `Nano/Codegen`,
  `Nano/Parser` (lists, paths, limits), `Nano/Run`, `Nano/SelfHost` (+ Bridge, Cert, SrcLink), `Nano/Base` (+ V2,
  Riscv), `Nano/Tests`, `Arm/apc/README.md` (172 -> 66 lines), `Arm/apc/NOTES.md`, `Blocks/NOTES.md`, bridge READMEs,
  `Main/README.md`, top `README.md` (MAP, driver with `l10`, layout row), `Nano/README.md`.
- **Notes:** `Testing/TRUST.md` (policy paragraph, trusted tools, "Final theorem, in words" now the current
  `nano_theorem`), `Testing/notes/TRUST.md` (model table, per-machine theorems, trusted-definition line numbers),
  `STATUS.md`, `MODEL_PROVENANCE.md` (new "Current pins" section; old sections marked as the 2026-11-20 record),
  `CRUFT_SWEEP.md`, `ENUM_GADGET.md`, `X86_PLAN.md`, `X86_STATUS.md`, `SCALAR_FREE.md`, `FE_SPEED.md`, `ROADMAP.md:127`.
- **Build files and scripts (full-line comments only):** `Main/lakefile.toml`, `Main/lakefile-arm.toml`,
  `lakefile.toml` (Chain434), `bridge/lakefile.toml`, `Arm/apc/lakefile.toml`, `main_checks.sh:6`, `deadcode.lean`,
  `axioms434.lean`.
- **Lean version:** "4.34.1" corrected where it named the toolchain. Where a comment justifies something by a check
  done on 4.34.1, it now says "checked on 4.34.1, not re-checked on 4.35.0-rc3" (not silently bumped).

## Left for the owner

### Spec/ (never edited; hash-pinned by Spec/FROZEN.sha256)
- `Spec/Alloc.lean:13-15,42-44,52-54`: `memoryNeeded` is described as "the most cells in use at any point" of the
  reported events. `compileC` reports one synthetic event `[.alloc (spaceC text inp)]` with `cellSize = 1`; `spaceC`
  is the noncomputable least sufficient work size `Msp`. Joint.lean and Compile.lean describe it differently again.
  Suggested single sentence: "least work size that suffices; noncomputable; bounded by `Msp_le`".
- `Spec/Alloc.lean:2,11-12,104-105`: "Moved here from `Compiler/AllocSpec.lean`", "compiler #1" (removed),
  "`CompileCorrect -> CompileCorrectWeak` … (below)": the proofs are in `Nano/Base/Compiler/AllocSpec.lean:11-23`.
- `Spec/Alloc.lean:97-103,111-112,130-131`: docstrings cite "(5) the finish state is Halted"; the list has (1)-(4).
- `Spec/Top.lean:28-29,91-93`, `Spec/Alloc.lean:4-10`: "returns to the caller" reads stronger than `returnAbsent`
  (the return address must be unmapped; the run ends there). On `riscv`, `step = none` also covers a trap.
- `Spec/ARM/README.md`: `Arm/sail`, `Arm/gen`, `Arm/model`, `Testing/notes/SPEC_ARM.md` (now `archive/SPEC_ARM.md`),
  `ArmSail.C_correct_armSail`, "C -> RISC-V -> rv2arm" as the headline route, the build line: all stale.
- `Spec/README.md:7`: `armSail` "built by `Arm/sail`" (folder removed; Sail.lean is kept, hash-pinned, built by nothing).
- `Spec/ARM/Sail.lean`: frozen but compiled by nothing; say "unbuilt" in its header or archive it.
- `Spec/Code.lean:2`, `Spec/ArrCode.lean:2-3`: `Proven/Compiler.lean`, `Proven/Words.lean`, `Proven/ArrExp.lean`,
  `Proven/Arr.lean`, `gen_arr.py` do not exist.
- `Spec/Riscv.lean:55-57,63-68`: `Implements` "kept because existing theorems are stated with it"; no file outside
  Spec uses `Implements` or `calleeSavedKept`.
- `Spec/Implements1.lean`: cites `Testing/notes/SPEC.md` (now `archive/SPEC.md`).
- `Spec/Tree.lean`, `Spec/Ty.lean`: built, imported by nothing.
- The merge gate never runs `spec_check.sh`, so "frozen" is not gated (scripts-docs 1.2).

### Nano/Codegen, Nano/Expr, Nano/Lexer, Nano/Ownership
LOCKED generator inputs (hash-pinned by Testing/scripts/generated.sha256; a comment edit makes `generated.py --check` fail until re-recorded), corrected text:
- `Nano/Lexer/Lex2.lean:1`: `Testing/notes/NANO_V2_CHECKPOINT.md` -> `Testing/notes/archive/...`; `:2` delete "Int64 4" from the tag list (no table has tag 4); `:5` `SYNTAX_EXP.md` -> archive path.
- `Nano/Lexer/Dsg.lean:2`: `Testing/notes/SYNTAX_EXP.md` -> archive path.
- `Nano/Lexer/Lay.lean:5`: slot 4 should read "previous token is a declaration modifier or `def`" (LaySpec.lean:98).
- `Nano/Ownership/Own.lean:2,5`: `NANO_V2_IR.md`, `NANO_V2_OWN.md` -> archive paths; `:3` "`OwnSpec.Linear`" -> "`OwnSpec.progOk` (proved: `NanoMain.LinearK`)".
- `Nano/Codegen/Gen.lean:2`: `NANO_V2_IR.md` -> archive path; `:35` "`b + 2^63 < a + 2^63`" -> "`a + 2^63 < b + 2^63`" (as the `g57` docstring :211); `:526` "κ = 2^19 words" -> "2^21 words" (`g_999 = 2097152`).

Open, not doc-only:
- E / D cover binary ops 1..7 only: the parser produces ops 8/9/10 (`^^^ / %`), E writes phrase `14 + op` with no range check (Emit.lean:425), phrases 22..24 are ite/Eq/Bool.true; D's tables lack the three names. Headers of Emit.lean / Dec.lean now say "tested, not proved, equal to the reference for ops 1..7 only". Real fix: `gen_emitstr.py` `OPS`, `gen_decstr.py` `NAMES` (locked), and wiring `check_E.sh` / `check_D.sh` into main_checks.
- Five Expr modules are EMPTY (`RvExpr`, `CExprTop`, `EntryC`, `CLeanExpr`, `CNat`); `expr_rv`, `self_expr_rv`, `self_expr_C` exist nowhere. Headers say so. Delete or restore. The natC = `NumSpec.slotNat` check they claimed is unproved.
- `Nano/Codegen/GenArm.lean:1` still says "PROTOTYPE, UNPROVEN": no theorem about GenArm's output was found on the release path (the release uses `e71`/JArm), so it was left.
- `f b b` with two read-only parameters is ACCEPTED (now stated in OwnSpec.lean:20-21, ALIAS_BUG.md, Ownership README); there is no accept test for it (fuzz/alias tests cover owned + read-only only).
- `OwnSpec.Linear` has no user (what is proved and used is `NanoMain.LinearK`); removing it is a code change.
- Version-dependent comments now read "checked on Lean 4.34.1, not re-checked on 4.35.0-rc3": Lex2Spec.lean:92-93 (the `nsName` root-name check, in a trusted spec), OwnPBase.lean:35-36, OwnPProg.lean:228-229, GenTop.lean:248, GenWidth.lean:997. Someone with a build should re-check.
- `Lex2Sound.lean` has no header (adding one shifts cited line numbers); "A2'" label in GenRef/GenAll (14+ places) untouched.
- `Testing/scripts/stages/readmes/{Codegen,Lexer}.md` are older copies of the folder READMEs (Codegen.md still calls Fixup.lean a "jump emission/patching lemma", omits JArm): keep one copy.
- `Testing/notes/ROADMAP.md:823` cites `Testing/notes/LEAN_RULES.md`, which exists nowhere; `TRUST_READ.md:545` quotes an old docstring with "LEAN_RULES M2".

### Nano/Parser
- LOCKED `Nano/Parser/Par1.lean:1`: cites `NANO_V2_ASTRA12.md` without path; should be `Testing/notes/archive/NANO_V2_ASTRA12.md`.
- parser-inv #9 (`RepAPI` documents `Rep h fs st`, real invariant is `Rep h ts st fs`), #11 (two relations named `Rep`), #12 (`hW : IsInpW` hypothesis always discharged by `isInpW`): code changes.
- parser-inv #10 (35 `[NumPnn]` markers naming files that no longer exist) and the bulk "box X" / "parser lead" / "Astra" labels: untouched. README has a legend; "box C" and "box D" could not be decoded from the archive note (README says so): confirm or delete.
- `NumSpec.lean:3-7`: now says "checked on Lean 4.34.1; not re-checked on 4.35.0-rc3". The cited Lean source line numbers still need a real re-check.
- `ParInvOps.lean:350-351`: one branch of `first | ... | simpa` is probably dead on 4.35; removal is a code change.
- `ParSpec.lean:4` / README "fuel = a bound that is never reached": proved only on the accepting side (parser-core 4.4); not changed.
- Review was wrong: parser-inv #4 (OwnWF and SelfOKP DO use ParInduct: `p_fuel_le` at OwnWF.lean:144, SelfOKP.lean:191). crosscut counts "ParInv* 51 / ParRun* 37" are 48 / 35.
- `Testing/notes/archive/SYNTAX_EXP.md:493` still lists Nat defaulting and offside as open (archive not edited); both are implemented (`NumSpec.numOkP`, `LaySpec.layOk`).

### Nano/Run, Nano/SelfHost
- Native ARM route and `blt`: `NatEnc.jk (.blt ..) = 0`, so `natEncJ` returns `none` for any J program containing `blt`, and Gen emits `blt` for signed `<` (Gen.lean:221). `compileNano` then returns `none`: the ARM headline says nothing for such programs (not unsound). Now stated in the `NatEnc.lean` header, `Nano/Run/README.md` and Testing/notes/TRUST.md; found by reading, not by a run.
- LOCKED `Testing/nano/v2self/cert/gen_cert.py` docstring: line 2 omits `All.lean` from the outputs; line 6 says `Cert/Out.lean` (it is `OutSpec.lean`); line 7 says "UNPROVEN ARM glue" (`Nano/Run/ArmRA*.lean` prove rv2arm); lines 10-11 give `lake build Nano.SelfHost.CertArm.All` / `CertArm.sem_rv2arm` (neither exists); line 12 says "pasted" (the script writes `PC.lean` itself).
- `Testing/nano/v2self/arm/test_arm.sh:83-91` messages speak of a "CertArm certificate" (the test only compares `Src.lean` text): echo strings, script logic, not edited. `Testing/nano/v2self/gen_cert.py` (older generator of the same name): delete or archive.
- Dead defs, headers now say "no user": `Loop.LoopR`/`dec`/`head`, `Templates.PV`/`EV`/`EVw`, `HeapEV.Fin1`, `Rel.relP_of`, `ArmEnc.hex8`.
- run-targets #13 (generic `NMid` lemmas sit in per-atom files), #17 (`ArmLoader` is also x86's loader contract: renamed `PermLoader`): code.
- `HostOn.lean:4` "Replaces SimW's `jOf`/`rel_init`/`fin_out`": not checked. `Cert/README.md`: the old "Defs40 OOMs at 4 jobs" claim was replaced by a generic hint (not verifiable).
- The 13 Run files in the statement closure (README section "Files inside the statement") are taken from TRUST_READ.md and checked against the import closure of `RunsDef`; `trust_closure` was not re-run.
- Review was wrong: `Nano/Main/SelfC.lean` exists (scripts-docs 1.18); the five NATIVE_ARM / NANO_V2_ARM notes are in `Testing/notes/archive/` (run-targets #9). Extra: `JT.sim_star` was cited in four places and does not exist (real lemma `JT.gsim`, GTarget.lean:157); fixed.

### Nano/Base, Nano/Main, Nano/Lib, Nano/Tests, TABLES.md
- Work labels left on lines not rewritten: Compile.lean:114, DBStageE.lean:56, ParCapBnd.lean:96, RvTop.lean:52, REVIEW.lean:31,46,55, Tests/AuditWitness.lean:39, V2/Lang.lean:13,163 ("D's", "O's", "worker 1").
- `Nano/Main/ArmTop.lean:25` docstring "always true for Sail": no verified replacement; left.
- `Nano/Base/V2/README.md:3` claims a Lean proof that the emitted words "refine the language semantics on the Sail model"; `Rel` / `sim_step` / `sim_star` do not exist, claim not verified; left. Its claim that selfcompile.sh runs V2 `Gen` is also unverified.
- `Riscv/Back/LinkL.lean`, `TopCore.lean`: headers now describe the real contents; the file names no longer match them (rename = code change).
- TABLES.md: measured 26 hand-edited files for a new operator (29 with x86); a new code needs 9 edits inside OpTab.lean (review said 7). Part 2 gate table left as the historical record.
- base-main-lib 2.x, 3.1-3.6 (set_option, linters, `#print axioms` in SemSelf/SemStable, `HaltFrame` imported by Base, `ROp` module, unread table columns): code changes.
- Review was wrong: 1.20 (TRUST.md SemCore line numbers were checked and corrected centrally; the row is at :81).

### bridge/
- `bridge/Bridge/Close/Prelude.lean` header was corrected, so the sha256 that `check_prelude.sh` PRINTS for it differs from earlier logs (nothing compares it; no doc quotes it).
- Dead code the headers now describe honestly but which is still there: `EvSkeleton.lean` (only `Fa2` used; `Fa2` is defined a second time in `Typed.lean:31`), `GenOkC/S/P` + `preOk` in `Gen/Check.lean`, `inferX` and `dropPi` (`Gen/Infer.lean`), the second `shapeB` (`Gen/ShapeB.lean` vs `Close/Gen.lean`), `Typed`/`Check`: deletion is a code change.
- `Gen/BufPrelude.lean:5` "equations ... not generated yet": could not verify; left.
- Literals `oM`, `oR`, ... in `Real/Nano*.lean`, `EngineAdd.lean`: headers now say "not re-checked here" (the `CheckNano.lean` / `CheckTiny.lean` they cited are removed). Restore a check or accept.
- `Transfer.lean`: the old `#print axioms` claim in the STATUS line was dropped (not re-verified).
- Work-package tags in ~100 headers (CLOSE-B, PROGCK-ALT-C, ...): not removed; a legend is in `Close/README.md`. T6/T7/NOK-COMPLETE/DENOTES-n have no confident source.
- Files without a header (bridge-close #15, gen-real #21): not added.
- `Testing/denotes_real/selfcheck.sh:10` runs `Bridge.Main` / `Bridge.nano_input`, which do not exist (script, not edited).
- Review was wrong: gen-real #6 (`preOk` has no user outside Gen/Check.lean), #14 (`dropPi` is used only inside Gen/Infer.lean).

### Arm/ and Testing/x86/
- `Arm/apc/Blocks/ArmBlockDefs.lean` is NOT a verbatim copy of `Testing/nano/v2self/arm/ArmBlock.lean` (`aluC` reads `OpTab.row`; extra `.blt` arms). Header now says so. `check_copy.sh` fails today and its line-2 comment still says "unchanged": decide the source of truth or delete the script (script change).
- LOCKED `Testing/x86/Spec/X86/Kraken.lean:20-21`: header says every memory operand goes through a SIB byte; `lea r64, [rip+disp32]` (lines 176-180) has none. Add "except `lea [rip+disp32]`". `x86DecodeMem` name / unused `pc` (arm-x86 #11): code.
- `ArmBlockDefs.lean:100` "A2' interim: rejected until the DeepMind N/V-flag proofs exist": not verified, left.
- `Arm/apc/README.md` set-up command: `arm64-semantics/ProofLib` dropped from the sparse-checkout set (lakefiles need only `Arm64`); not test-run.
- arm-x86 #17 (does `Spec.+` in Main/lakefile-arm.toml try to build `Spec.ARM.Sail`?): not a doc fix.
- Review was wrong: XSem.lean never said "21"; `def apc (L : Lay) : Machine` still exists in Apc/Mach.lean (the old README said it was removed).
- .lean line counts +1 (new header line): Arm/apc/Apc/Flags.lean, Testing/x86/X86K/M1.lean, KProbe.lean.

### Scripts, setup, generated or pinned files (not edited)
- `Testing/setup/box.sh`: sets up Lean 4.29.0, the old RV model, builds `Arm.CompilerArm Legacy.…`; unusable.
- `Testing/scripts/reorg_move.py`: contains the literal `Nano/<stages>` in code; cannot run. `chain434_roots.py`,
  `sorry_scan.sh:19` still serve the out-of-date `Chain434` lib. `lakefile.toml:2` inline comment "Legacy is not built".
- `Testing/scripts/regress_fuzz.py`: default old compiler is `origin/main` (2026-11-22), not the green line.
- `Testing/scripts/generated.py:31-37`: group `certarm-src` runs `cert/dump_pc.lean` but does not list it as an input.
- `Testing/nano/v2self/examples/README.md:31,57,96`: Lean 4.29.0, `Nano.Main.Main`; a recorded result, left.
- `Testing/notes/TRUST_READ.md`: a dated banner was added; the body (line numbers, file lengths, no OpTab / CmpTab) is
  a measurement of 2026-12-04 and needs a re-run of `trust_closure.sh` + `trust_report.py`.
- `Testing/notes/MODEL_PROVENANCE.md`: no detailed record of the 4.35 RISC-V regeneration (flags, lean-sail version,
  model hash) and no Kraken section; only pins found in the tree are listed.
- `Testing/notes/ROADMAP.md:325-847`: about 20 cites of notes that exist on no branch of this tree
  (`SIMPLIFY_AUDIT.md`, `ABSTRACT_SURVEY.md`, `LEAN_RULES.md`, `Nano/SelfHostFinal.lean`, …); `ARCHIVE.md` cites
  `ARRAYS.md`, `BOOK_SURVEY3.md` by their old path on purpose.
- Per-kind file/line tables (code / spec / proof / generated / test) in the top README, `Nano/README.md`,
  `Testing/README.md`: no script produces them; totals were re-measured and the split is marked as an older count.
- `Testing/TRUST.md`: the 2x2 table and the status table are measurements of 2026-11-30 / f9ee5129, not re-run.
- Work-package labels in headers ("box C", "Astra-11", "CLOSE-B", "A2'", …): not bulk-removed; legends are in the
  Parser and Close READMEs.
- Everything in the review notes that needs a code change (sections 2-4 of each note).
