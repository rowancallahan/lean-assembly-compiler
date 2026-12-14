# Inventory: ReturnAbsent hyp (after StartCorrect) + `∧ Halted machine finishState` (last conjunct) on CompileCorrect/CompileRuns
Legacy/ excluded. kinds: S=statement, O=obtain-destructure, C=constructs, A=applies. Line numbers approximate (grep).
Convention: "+RA" = add `(ra : ReturnAbsent machine startState call)` binder right after the StartCorrect binder/arg;
"+H" = add `∧ Halted ...` as last conjunct / extra `hh` component in anonymous ctor.
NOTE on StartCorrect: no place needs to change for StartCorrect itself; the only literal constructor is LinkL:131 (unchanged).
Also Machine instances (Spec/RiscvMachine, ARM/Sail, ARM/DeepMind) must supply whatever `Halted`/`ReturnAbsent` need (not in scope here).

## Spec
- Spec/Alloc.lean:112 CompileRuns | S | +RA after StartCorrect (l.117); +H after `machine.configured finishState` (l.~125)
- Spec/Alloc.lean:130 CompileCorrect | S | +RA (l.135); +H at end of conjunction (l.~145)
- Spec/Alloc.lean:65,81 CompileRunsWeak/CompileCorrectWeak | unchanged (but see AllocSpec .weak below: they now CANNOT be derived)
- Spec/Loader.lean:19 CompileCorrectLoaded | S (restates) | +RA after StartCorrect (l.25) [before LoaderMaps]; +H
- Spec/Loader.lean:41 CompileRunsLoaded | S (restates) | +RA (l.47); +H
- Spec/Top.lean:70 StartCorrect | unchanged; (ReturnAbsent/Halted must be defined in Spec/Top or Alloc, not present anywhere yet)

## Nano / Base (compiler, RISC-V back)
- Nano/Base/Compiler/AllocSpec.lean:11 CompileRuns.weak | O+A | proof applies `h ... hs ho` and `obtain ⟨...,hflag,-,-⟩`; Weak has NO RA hyp, so cannot supply the new arg -> theorem becomes unprovable. Decide: drop it, or give Weak the RA hyp, or derive RA from StartCorrect.
- Nano/Base/Compiler/AllocSpec.lean:18 CompileCorrect.weak | O+A | same problem; `obtain ⟨..,hread,-⟩` is OK (tail `-`).
- Nano/Base/Riscv/Back/LinkL.lean:74 CompileCorrectRV | S (restates CompileCorrect, Nat-keyed frame) | +RA after StartCorrect (l.79); +H (`Halted riscv finishState`)
- Nano/Base/Riscv/Back/LinkL.lean:94 CompileCorrectRV.correctL | O+C+A | `intro` gets extra `hra`; `obtain ⟨..,hcfg⟩` add `hhalt`; `refine ⟨..,hkept,hcfg,hhalt⟩`; pass hra to `h`
- Nano/Base/Riscv/Back/LinkL.lean:105 implements_of_compileL | A (indirect) | uses CompileCorrectRV `correct`; must now supply RA (for Implements1With start) and Implements1With must be OK w/ extra conclusion; check body past l.131
- Nano/Base/Riscv/Back/LinkL.lean:131 `hstart : StartCorrect riscv s call ... := { configured := hcfg, ... }` | C | only structure-instance StartCorrect in repo; unchanged, but need to build ReturnAbsent from Implements1With hyps (hra/hrac) next to it
- Nano/Base/Riscv/Back/Top.lean:90,194,225,243 implements1_top/compile_top/compile_correct/compile_frame | takes StartCorrect hyp; conclusion is Weak-like (no Alloc.CompileCorrect mention) -> unaffected unless these are meant to feed CompileCorrectRV (S3/Ir `*_correctL` instances live outside repo: only referenced in Testing/notes md + Testing/scripts/axioms_ir-strong.lean)
- Nano/Base/V2/Gen.lean:4 comment only.

## Nano / Run (host lift; produce the conclusion)
- Nano/Run/HostOk.lean:36 host_ok (concl l.49-55 `...KeptRegisters ∧ configured`) | S+C | +RA hyp (after `sc`), +H conjunct; proof must show Halted
- Nano/Run/HostOom.lean:52 host_room, :135 host_tiny | S+C | same (+RA after `sc` l.58/141; +H on the oom-path conclusion too since CompileRuns needs it)
- Nano/Run/HostGen.lean:42,71,105 (enter/start lemmas taking `sc : StartCorrect`) | A | thread RA only if they must derive Halted; else untouched
- Nano/Run/Target.lean:153-156, Nano/Run/GTarget.lean:101 (field types mention StartCorrect, not CompileCorrect) | S | probably untouched; revisit if host lemmas need RA inside the invariant
- Nano/Run/{A64Sem,ArmEnc,RunsShift}.lean | comments only

## Nano / Main
- Nano/Main/TopOn.lean:115 CompileCorrectP | S (restates) | +RA (l.121, before `ld`), +H
- Nano/Main/TopOn.lean:137 CompileRunsP | S (restates) | +RA (l.143), +H
- Nano/Main/TopOn.lean:155 cc_of_P | A | add `ra` to lambda binders, pass to h (before `trivial`)
- Nano/Main/TopOn.lean:159 cr_of_P | A | same
- Nano/Main/TopOn.lean:163 run_ok | S+C | statement restates conclusion (l.169-171) -> +RA hyp, +H; proof `exact ⟨s',r,pc,..cf⟩` add halted
- Nano/Main/TopOn.lean:195 C_correct_g | O+C+A | `intro ...` add `ra`; `run_ok ... ` call add ra; `obtain ⟨c,..⟩` patterns unaffected
- Nano/Main/TopOn.lean:211 C_runs_g | O+C | `intro` add `ra`; the three `obtain ⟨s', r, pc, st, fr, kp, cf⟩ := host_tiny/host_room` (l.~236,246) + `exact ⟨s',r,pc,..,kp,cf⟩` (l.~241,252,258) need extra halted component; the run_ok destructure `⟨s',r,pc,st,-,-,fr,kp,cf⟩` (l.~255) needs the halted component too (currently 9 comps)
- Nano/Main/TopOn.lean:267,272 C_correct_on / C_runs_on | A (term-mode) | no edit (just rename of P types) but types change
- Nano/Main/NativeTop.lean:32,37 C_correct_native/C_runs_native | S (CompileCorrectP/RunsP) | no text edit, type follows P defs
- Nano/Main/NativeEnc.lean:48,53 C_correct_nativeE/C_runs_nativeE | same | no text edit
- Nano/Main/NativeNano.lean:160,165 C_correct_nano/C_runs_nano | same | no text edit
- Nano/Main/NativeRelease.lean:13,17 C_correct_native_release/C_runs_native_release | same | no text edit
- Nano/Main/ArmTop.lean:15,20,27,32,38,43 C_correct_armG/C_runs_armG/_arm/_rv2arm | same | no text edit
- Nano/Main/RvTop.lean:41 C_correctLO : CompileCorrect riscv compileC | S+A | `cc_of_P (C_correct_on ..)` unchanged text; type changes
- Nano/Main/RvTop.lean:48 C_runsO, :52 C_runs | S+A | same (cr_of_P)
- Nano/Main/SelfLink.lean:~43 self_correct | S (restates CompileCorrect concl) + A (l.60 applies C_correctLO) | +RA hyp after `startsRight`, +H conjunct, pass ra to C_correctLO; `exact h` then matches
- Nano/Main/SelfC.lean:~52 self_correct_C | S (restates) + A | +RA, +H, pass ra to self_correct
- Nano/Main/RunsTopO.lean:~12 self_runs_C | S (restates CompileRuns concl) + A (l.25 applies C_runsO) | +RA after startsRight, +H, pass ra
- Nano/Main/REVIEW.lean:23,47,59,70,78,102 | #check/#print axioms only; docstring at l.16-24,44 describes statements (text refresh)

## Nano / Expr (consumers of CompileCorrect / Loaded)
- Nano/Expr/MachExpr.lean:61 correct_expr | A+O | `H ... startsRight outputFits enough` -> add ra; `obtain ⟨fs,hrun,-,-,hmem,-⟩` OK (tail -)
- Nano/Expr/MachExpr.lean:28 ExprCorrect, :48 ExprCorrectLoaded | S (hyps) | +RA hyp after StartCorrect (l.36,51) so correct_expr can pass it
- Nano/Expr/MachExpr.lean:69 correct_expr_loaded | A+O | same as above
- Nano/Expr/Entry.lean:36 EntryCorrect, :50 EntryCorrectLoaded | S | +RA hyp (l.42,54)
- Nano/Expr/Entry.lean:59 entry_correct, :69 entry_correct_loaded | A+O | `intro` add hra; pass to H; obtain tail `-` OK
- Nano/Expr/Chk.lean:72 entryD, :82 entryD_loaded | S+A | +RA hyp (after hstart l.76/87), pass to entry_correct(_loaded)
- Nano/Expr/SelfSrc.lean:46 SelfExpr, :55 SelfExprLoaded | S | +RA hyp (l.48,57)
- Nano/Expr/SelfSrc.lean:64 self_expr, :72 self_expr_loaded | A+O | `intro` add hra; pass to H; obtain tail `-` OK
- Nano/Expr/EntrySrc.lean:12 Finishes (def restating CompileCorrect concl, l.13-20) | S | +`∧ Halted machine finishState` (last conjunct)
- Nano/Expr/EntrySrc.lean:23 entrySrc, :36 entrySrc_loaded | S+A+O | +RA hyp after hstart; pass to H; `obtain ⟨fs,h⟩ := H ...; exact ⟨fs,h⟩` stays valid (h is the conj)
- Nano/Expr/RvExpr.lean:9-12 expr_rv/self_expr_rv/entry_rv | A | no text edit (type changes)
- Nano/Expr/CExprTop.lean:12 self_expr_C | S+O+A | +RA hyp after startsRight, pass to self_correct_C; `obtain ⟨fs,hrun,-,-,hmem,-⟩` OK

## Main
- Main/Joint.lean:49 joint_gen | S+A | inner ∀ add RA hyp after StartCorrect (l.56); lambda `fun compiled inp v s call hc hin hcap hev hst hfit hmem` add `hra` after hst; pass to entryD
- Main/Joint.lean:67 joint_gen_loaded (CompileCorrectLoaded) | S+A | RA after StartCorrect (l.75), same lambda change, entryD_loaded
- Main/Joint.lean:89 joint_close | S+A | RA (l.99), lambda + entryD
- Main/Joint.lean:~126-135 docs of `Finishes`/StartCorrect (text), :137 nano_close | S+A | RA (l.147), `Finishes` gets Halted automatically; lambda + entrySrc
- Main/Joint.lean:162 nano_close_loaded | S+A | RA (l.172), lambda + entrySrc_loaded
- Main/JointCloseSail.lean:~13 joint_close_sail | S (restated) + A | RA after StartCorrect (l.23); term `nano_close V ArmSail.C_correct_native_release_armSail ..` unchanged
- Main/JointCloseDM.lean:~22 joint_close_dm | S (restated) + A | RA (l.30) before LoaderMaps; docstring l.17 about `Finishes`

## Arm / sail (ArmSail)
- Arm/sail/ArmSail/Top.lean:58 C_correct_armSail | S+A | lambda `fun program compiled f eI eO a s call h1 h2 h3 h4 h5 =>` add `hra` after h3 (l.59); call `C_correct_rv2arm a64Sail (by decide) ... h3 (loader_ok _ _ _ _) h4 h5` -> insert hra after h3 (l.60)
- Arm/sail/ArmSail/Top.lean:62 C_runs_armSail | S+A | same for runs lambda (l.63) and call (l.64)
- Arm/sail/ArmSail/TopN.lean:11 C_correct_native_release_armSail | S+A | same (l.12-13)
- Arm/sail/ArmSail/TopN.lean:15 C_runs_native_release_armSail | S+A | same (l.16-17)
- Arm/sail/ArmSail/ExprSail.lean:10-13 expr/self_expr/entry_armSail | A | no text edit
- Arm/sail/ArmSail/{Axioms,AxiomsN}.lean | #print axioms only (names unchanged); NonVacuous.lean | comment only

## Arm / apc (Blocks)
- Arm/apc/Blocks/ArmDMTop.lean:21 C_correct_armDM (CompileCorrectLoaded) | S+A | lambda (l.22-23) `... h1 h2 h3 hl h4 h5` insert `hra` after h3 (before hl); call C_correct_rv2arm (l.24) likewise
- Arm/apc/Blocks/ArmDMTop.lean:26 C_runs_armDM | S+A | same (l.27-29)
- Arm/apc/Blocks/ArmDMNTop.lean:11,17 C_correct_native_armDM/C_runs_native_armDM | S+A | same pattern (l.13-15, 19-21)
- Arm/apc/Blocks/ArmDMETop.lean:12,18 C_correct_nativeE_armDM/C_runs_nativeE_armDM | S+A | same (l.14-16, 20-22)
- Arm/apc/Blocks/ArmDMNanoTop.lean:12,18 C_correct_nano_armDM/C_runs_nano_armDM | S+A | same (l.14-16, 20-22)
- Arm/apc/Blocks/ArmDMRelease.lean:8,11 C_correct_native_release_armDM/C_runs_native_release_armDM | S+A | term-mode, no text edit
- Arm/apc/Blocks/ExprDM.lean:11-16 | A | no text edit
- Arm/apc/Blocks/{Axioms,AxiomsDM,AxiomsDMETop,AxiomsDMNTop,AxiomsDMNanoTop,AxiomsDMRelease}.lean | #print axioms only; A64Inst.lean comment only
(Each of the Eq.subst bodies carries a `fun program compiled f eI eO a s call h1 h2 h3 hl h4 [h5] =>`; count of binders +1.)

## Arm / proofs
- no references found (rg over Arm/proofs: none).

## Testing
- Testing/scripts/axioms_ir-strong.lean:2,3,10 `#print axioms Proven.Top.Alloc.CompileCorrect.weak / CompileRuns.weak / CompileCorrectRV.correctL` | names must still exist (see .weak problem)
- Testing/scripts/expected-axioms.txt:975-981 | expected output for the above; regenerate
- Testing/scripts/{axioms434,deadcode}.lean | names only (C_correct_on, C_runs_on, C_correctLO, C_runsO, self_runs_C, ...) | no edit unless a name is removed
- Testing/nano/ps3/gen_a3.lean:65, gen_sli.lean:92 `correct` | S+A (weak-shaped statement) | calls `Proven.S3.compile_correct` (Back/Top.lean, Weak-like, unaffected); stale/generated, no change expected
- Testing/notes/*.md (IR_STRONG, NANO_V2_MAIN, ROADMAP) | prose mention only

## Key risks
1. CompileCorrect.weak / CompileRuns.weak (AllocSpec.lean) become unprovable: Weak keeps no ReturnAbsent hyp.
2. All `fun program compiled f eI eO a s call h1 h2 h3 [hl] h4 [h5]` lambdas (ArmSail Top/TopN, ArmDM*Top) need a new binder after h3.
3. Every proof that PRODUCES the conclusion (host_ok, host_room, host_tiny, run_ok, C_runs_g oom branches, CompileCorrectRV.correctL) needs a Halted proof; Halted/ReturnAbsent definitions do not exist yet (rg: none).
4. P/Loaded/RV restatements (CompileCorrectP, CompileRunsP, CompileCorrectLoaded, CompileRunsLoaded, CompileCorrectRV, Finishes, self_correct*, self_runs_C, Joint*, JointClose*) are manual copies: must be edited in lockstep, else cc_of_P / `exact h` mismatch.
5. obtain patterns that end in `-` (Expr/*, AuditWitness `⟨fin,h1,h2,h3,h4,-⟩`) keep working; AuditWitness.lean:35 needs only a new hyp arg `ra` (ex1_applies/ex1_applies_5 gain RA hyp, l.29,43; ex1_applies_5 passes it).
