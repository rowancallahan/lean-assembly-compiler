# What the proofs rest on (read before citing a theorem)

Every correctness theorem here says: the compiled code computes the source function **on a given machine model**.
The theorem is only as good as that model and the tool that turned it into Lean. Owner's position (2026-11-20): we use
these models because they are far closer to the real ISA, and far better for bug prevention, than trusting an
unverified C compiler — but their details are not guaranteed and should be taken with care.

| target | model | how it becomes Lean | caveats |
|---|---|---|---|
| RISC-V | official Sail RISC-V (sail-riscv) | Sail's Lean backend | backend marked **HIGHLY EXPERIMENTAL** by Sail (0.19/0.20); not a tagged release (commits in MODEL_PROVENANCE.md) |
| ARM (Sail; REMOVED from the main line 2026-12-04, ARCHIVE.md; `Spec/ARM/Sail.lean` kept, not built) | official Arm-derived Sail ARMv9.4-A (sail-arm) | Sail's Lean backend + patch + partition | same experimental backend; hand-pinned EL3/MMU-off configuration (not reset-reached); sp not claimed (temporary exception) |
| ARM (DeepMind) | DeepMind arm64 Lean model | written in Lean by its authors | third-party model, not Arm's; coverage of what we use only |
| x86-64 (planned) | Sail x86 translated from ACL2 x86isa | ACL2 → Sail translator → Sail Lean backend | community/translated, two generation steps, possibly incomplete or out of sync with current Sail |

How the ARM theorems are built (affects trust; owner, 2026-11-20):
- **ARM code is a translation of RISC-V code.** nano compiles to RISC-V; `rv2arm` translates those words to AArch64.
  `C_correct_armSail` / `C_correct_armDM` prove compiler + translator on each ARM model (both from the generic
  `C_correct_arm` over the `A64Sem` interface). A native ARM backend is planned (ROADMAP); until then ARM code inherits
  RISC-V's shape (about 3.6x more ARM instructions than RISC-V on rle.lean).
- **Statement level.** RISC-V: `CompileCorrect riscv compileC`, machine defined in `Spec/`. Sail ARM:
  `CompileCorrect armSail …`, machine defined in `Spec/ARM/Sail.lean` (spec-arm; pending owner approval of the new
  `Spec/` text). DeepMind ARM: `CompileCorrectLoaded armDM ArmDMExecutable ArmDMWritable …` (`Spec/ARM/DeepMind.lean`,
  `Spec/Loader.lean`), i.e. only for
  start states where the loader mapped the code executable and the input/output/work blocks readable+writable
  (DeepMind's model has page permissions; Sail ARM has none, so the condition is always true there).
- **ARM self-hosting** (the ARM build of the compiler compiling itself) is tested (cross_check 8/8, fuzzing), not a
  separate theorem.

Mitigations: the compiler only uses a few dozen basic instructions (moves, ALU, shifts, multiply, compare/branch,
loads/stores, call/return), where these models are most likely right; every model is fuzzed against QEMU on
real binaries; RISC-V and ARM are proved on independent models where possible (Sail ARM and DeepMind ARM);
exact sources, commits, generator versions and patches are recorded in MODEL_PROVENANCE.md and regenerated, not hand-edited.
Unusual behaviour in rare instructions, system state, or encodings we do not emit is outside what we rely on — and
outside what we checked.

---

## The main theorem: where its trust statement is

`Testing/TRUST.md` (outside this folder) is the trust statement of `Joint.nano_close` / `nano_correct` / `nano_theorem`:
the 2×2 checks (Lean kernel / con-leche on prelude / theorem), the one external check (`check_prelude.sh`), the
trusted tools, the Sail ARM `real = Float` defect and the policy (ARM proved on DeepMind only), the rc3 axioms note,
and the owner-approved changes to trusted definitions (G5 `NanoMain.Sem`, rc3 `Bridge.Real.trName`). It is not
repeated here.

## Headline statements (consolidation phase, 2026-12-04; text unchanged by this phase)

| statement(s) | file | pinned by |
|---|---|---|
| `Joint.nano_theorem`, `nano_correct`, `nano_close` (+ `_loaded`; helpers `joint_gen*`, `joint_close`, `nano_close_ck*`) | Main/Joint.lean | Testing/TRUST.md; `main_checks.sh` axiom step |
| `Joint.nano_correct_lean` | Main/JointLean.lean | same |
| `JointCloseDM.nano_theorem_dm`, `nano_correct_dm`, `joint_close_dm` | Main/JointCloseDM.lean | Main/lakefile-arm.toml roots |
| `JointCloseSail.*` (Sail ARM) | removed from the main line 2026-12-04 (owner F2); ARCHIVE.md | gated last at keep_round1_backend-divxor @ 051035f0 |
| `NanoMain.C_correctLO`, `C_runsO`, `C_runs`, `self_correct_C`, `self_runs_C`, `shiftInv`, `Cert.sem_C`, `AuditSpace.spaceC_ex1_eq` | Nano/Main/REVIEW.lean (imports RvTop, SelfC, RunsTopO, Cert.All, MainShift4, Tests.AuditSpace) | Testing/scripts/review_axioms.txt |
| `Proven.*` compiler-#1 theorems (69) | removed from the main line 2026-12-04 (owner F3); ARCHIVE.md | no longer pinned (statement_check.sh removed) |
| `Spec/` | Spec/*.lean | Spec/FROZEN.sha256 |

## Trusted definitions the headline statements mention

Lines = the definition's own text (to the next declaration), not its dependencies. Re-checked on keep_round1_trim (2026-12-04);
first measured on keep_round1_cruft @ 8726251. Sizes of import closures: CONSOLIDATION.md §1.

| definition | file:line | lines | note |
|---|---|--:|---|
| `Machine` | Spec/Top.lean:13 | 8 | Spec (frozen) |
| `Runs`, `Call`, `readMemory`, `StartCorrect` | Spec/Top.lean:23, 44, 53, 73 | 4, 8, 2, 26 | Spec |
| `CompiledA`, `memoryNeeded`, `CompileCorrect` | Spec/Alloc.lean:47, 53, 132 | 4, 2, 20 | Spec |
| `LoaderMaps`, `CompileCorrectLoaded` | Spec/Loader.lean:9, 19 | 8, 21 | Spec |
| `riscv` | Spec/RiscvMachine.lean:36 | 9 | Spec; Sail RV64 model underneath |
| `armDM`, `ArmDMExecutable`, `ArmDMWritable` | Spec/ARM/DeepMind.lean:27, 37, 41 | 8, 2, 2 | Spec/ARM; DeepMind arm64 underneath. A second `armDM` (namespace `Proven.Apc.Blocks`) is at Arm/apc/Blocks/ArmDM.lean:29, not in a headline statement |
| `SrcC`, `pOf`, `compileC` | Nano/Main/Compile.lean | 2, 3, 4 | `pOf` is `Classical.choose` over the relational parser spec (inside `NoCap`) |
| `compileNano` | Nano/Main/NativeNano.lean:25 | 1 | DM headline's compiler |
| `X`, `emit`, `emitAll`, `emitXs` | Nano/Expr/ExprSpec.lean:12, 231, 390, 416 | 3, 75, 2, 15 | the front end in the hypothesis `emitXs src = .ok o` |
| `LaySpec.layOk` (→ `go`, `word`, `tok`, `bar`, …) | Nano/Lexer/LaySpec.lean | ~200 | `emitXs`'s last check (Lean's offside rules, Testing/notes/LAYOUT.md); C's `l10` = it (`l10_eq`) |
| `NoCap` | Nano/Expr/Entry.lean:25 | 1 | unfolds to `pOf` + `Sem κC` |
| `Sem`, `means`, `defMeanR`, `defMeanX`, `depthOf`, `κC`, `prim` | Nano/Main/SemCore.lean:187, 181, 161, 178, 167, 196, 43 | ~40 | reference semantics (G5 extension, TRUST) |
| `Finishes` | Nano/Expr/EntrySrc.lean:12 | 10 | copy of `CompileCorrect`'s conclusion |
| `Ev`, `EvB`, `EvL`, `progOf` | Nano/Expr/Correct.lean:11, 31, 40, 1286 | 20, 9, 3, 1 | in `nano_close`, `joint_close_dm` |
| `binV`, `prim` (Expr) | Nano/Expr/Eval.lean:17, 25 | 5, 11 | used by `Ev` |
| `mainX` | Nano/Expr/MachExpr.lean:15 | 1 | `NanoTiny.mainX` (bridge/Bridge/Real/NanoTiny.lean:23) is a verbatim copy, `Joint.mainX_eq` |
| `EmittedModel`, `DenotesMainV`, `MainDenotes` | Main/Joint.lean:214, 27, 228 | 12, 3, 2 | the conclusion's shape |
| `Close.envClose` (→ `groupsOf`, `genClose`, …) | bridge/Bridge/Close/Final.lean:25; Close/Gen.lean:81, 83 | 1 + several hundred | the model's environment (largest trusted definition outside con-leche) |
| `Close.renameProg` | bridge/Bridge/Close/Rename.lean:33 | 2 (+ `renN`/`renX`/`renDom`, 13) | |
| `Close.PreludeOk`, `PreOk` | bridge/Bridge/Close/Final.lean:349; Close/Gen.lean:156 | 3, 6 | the one external check |
| `Close.ProgCkN` | bridge/Bridge/Close/Gen.lean:202 | 2 | `nano_close_ckN` only |
| `tr`, `trName`, `trComp`, `splitDots`, `rootStr` | bridge/Bridge/Real/Tr.lean:38, 31, 28, 12, 18 | 8, 2, 2, 4, 5 | Expr → con-leche term (rc3 change, TRUST) |
| `encL` | bridge/Bridge/Real/NanoDen.lean:35 | 3 (+ ~15) | byte list → con-leche term |
| `Gen.genDef` | bridge/Bridge/Gen/Prog.lean:59 | 33 | δ clause |
| `FrontEndOk`, `DeclsMatch`, `normF`, `findDefn`, `leanVal`, `eqDefRhs`, `isMatcherName`, `unfoldM`, `betaF` | Main/JointLean.lean:91, 83, 78, 24, 42, 36, 47, 52, 67 | 3, 3, 2, 4, 4, 4, 3, 13, 9 | `nano_correct_lean` only |
| `Ref` | Nano/SelfHost/Cert/Rules.lean:12 | 1 | `Cert.sem_C` |
| `PC.all`, `Sh.mLean` | Nano/SelfHost/Cert/PC.lean (generated), Cert/OutSpec.lean:37 (generated) | — | `Cert.sem_C`: C's parsed source and its Lean function |
| con-leche `Denotes`, `Model`, `Env`, `Declaration`, `CvalParams`, `checkDecls`, `SetTheory`, `push` | dependency (con-leche @ 3b37939f) | — | trusted as con-leche's |
