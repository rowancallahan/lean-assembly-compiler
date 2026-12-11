# What the proofs rest on (read before citing a theorem)

Every correctness theorem here says: the compiled code computes the source function **on a given machine model**.
The theorem is only as good as that model and the tool that turned it into Lean. Owner's position (2026-11-20): we use
these models because they are far closer to the real ISA, and far better for bug prevention, than trusting an
unverified C compiler — but their details are not guaranteed and should be taken with care.

| target | model | how it becomes Lean | caveats |
|---|---|---|---|
| RISC-V | official Sail RISC-V (sail-riscv) | Sail's Lean backend | backend marked **HIGHLY EXPERIMENTAL** by Sail (0.19/0.20); not a tagged release (commits in MODEL_PROVENANCE.md) |
| ARM (DeepMind) | DeepMind arm64 Lean model (google-deepmind/code-verification @ b0f729a, not vendored) | written in Lean by its authors | third-party model, not Arm's; coverage of what we use only; has page permissions (loader contract `LoaderMaps`) |
| x86-64 (opt-in build) | Kraken's x86-64 semantics (AeneasVerif/kraken @ 120924f9, MIT, not vendored) | written in Lean by its authors | third-party model; the machine `x86K` and its fixed-length decoder are the PROPOSED file `Testing/x86/Spec/X86/Kraken.lean`, not under `Spec/`, pending owner review (X86_STATUS.md) |
| ARM (Sail) | not a target | — | removed from the main line 2026-12-04 (ARCHIVE.md); `Spec/ARM/Sail.lean` is kept and hash-pinned but built by nothing |

How the per-machine theorems are built (affects trust):
- **RISC-V.** `C_correctLO : CompileCorrect riscv compileC` (Nano/Main/RvTop.lean, root package, Sail RV model). No Lean
  file applies `Joint.nano_theorem` to it: the headline on RISC-V is two theorems in two packages, joined by the reader.
- **ARM (DeepMind), the headline.** `C_correct_native_release_armDM : CompileCorrectLoaded armDM ArmDMExecutable
  ArmDMWritable compileNano` (Arm/apc/Blocks/ArmDMRelease.lean), applied in Main/JointCloseDM.lean (`nano_theorem_dm`).
  `compileNano` is the native route: Gen's J words translated by the nano program `e64` (Nano/Codegen/JArm.lean), proved
  generically over the step interface `A64SemN` (Nano/Main/NativeRelease.lean `C_correct_native_release`).
  Known limit (by reading Nano/Run/NatEnc.lean, not by a run): the native translator rejects a J program that
  contains `blt` (signed `<`), so `compileNano` returns `none` for it and the ARM headline says nothing about it.
  The loader contract restricts the theorem to start states where the code is mapped executable and the
  input/output/work blocks readable+writable (`Spec/ARM/DeepMind.lean`, `Spec/Loader.lean`).
- **ARM (DeepMind), the older rv2arm route.** `C_correct_armDM` (Arm/apc/Blocks/ArmDMTop.lean): C's RISC-V words
  translated to AArch64 by `rv2arm`, from the generic `C_correct_rv2arm` over `A64Sem` (Nano/Main/ArmTop.lean). Proved,
  not the headline.
- **x86-64 (Kraken).** `X86K.C_correct_release_x86K : CompileCorrectLoaded x86K X86Executable X86Writable
  compileNanoX86` (Testing/x86/X86K/XRelease.lean), applied in Main/JointCloseX86.lean (`nano_theorem_x86`).
- **Self-hosting on ARM / x86** (the native build of the compiler compiling itself) is tested (fixpoints, cross checks,
  fuzzing: `Testing/scripts/selfhost_gate.sh`), not a separate theorem.

Mitigations: the compiler only uses a few dozen basic instructions (moves, ALU, shifts, multiply, compare/branch,
loads/stores, call/return), where these models are most likely right; every model is fuzzed against QEMU on
real binaries;
exact sources, commits, generator versions and patches are recorded in MODEL_PROVENANCE.md and regenerated, not hand-edited.
Unusual behaviour in rare instructions, system state, or encodings we do not emit is outside what we rely on — and
outside what we checked.

---

## The main theorem: where its trust statement is

`Testing/TRUST.md` (outside this folder) is the trust statement of `Joint.nano_close` / `nano_correct` / `nano_theorem`:
the 2×2 checks (Lean kernel / con-leche on prelude / theorem), the one external check (`check_prelude.sh`), the
trusted tools, the policy (ARM proved on DeepMind only), what of the layout check and the operator tables is in the
statement, the rc3 axioms note,
and the owner-approved changes to trusted definitions (G5 `NanoMain.Sem`, rc3 `Bridge.Real.trName`). It is not
repeated here.

## Headline statements (consolidation phase, 2026-12-04; text unchanged by this phase)

| statement(s) | file | pinned by |
|---|---|---|
| `Joint.nano_theorem`, `nano_correct`, `nano_close` (+ `_loaded`; helpers `joint_gen*`, `joint_close`, `nano_close_ck*`) | Main/Joint.lean | Testing/TRUST.md; `main_checks.sh` axiom step |
| `Joint.nano_correct_lean` | Main/JointLean.lean | same |
| `JointCloseDM.nano_theorem_dm`, `nano_correct_dm`, `joint_close_dm` | Main/JointCloseDM.lean | Main/lakefile-arm.toml roots |
| `JointCloseX86.nano_theorem_x86` (opt-in) | Main/JointCloseX86.lean | Main/lakefile-x86.toml; `X86=1` step of main_checks.sh; machine not in `Spec/` |
| `JointCloseSail.*` (Sail ARM) | removed from the main line 2026-12-04 (owner F2); ARCHIVE.md | gated last at keep_round1_backend-divxor @ 051035f0 |
| `NanoMain.C_correctLO`, `C_runsO`, `C_runs`, `self_correct_C`, `self_runs_C`, `shiftInv`, `Cert.sem_C`, `AuditSpace.spaceC_ex1_eq` | Nano/Main/REVIEW.lean (imports RvTop, SelfC, RunsTopO, Cert.All, MainShift4, Tests.AuditSpace) | Testing/scripts/review_axioms.txt |
| `Proven.*` compiler-#1 theorems (69) | removed from the main line 2026-12-04 (owner F3); ARCHIVE.md | no longer pinned (statement_check.sh removed) |
| `Spec/` | Spec/*.lean | Spec/FROZEN.sha256 |

## Trusted definitions the headline statements mention

Lines = the definition's own text (to the next declaration), not its dependencies. Line numbers of the Nano/, bridge/
and Main/ rows were re-measured 2026-12-10 (the `def` / `inductive` / `structure` line); the Spec/ rows and the JointLean,
Cert rows were not. Sizes re-checked on keep_round1_trim (2026-12-04);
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
| `compileNano` | Nano/Main/NativeNano.lean:26 | 1 | DM headline's compiler |
| `X`, `emit`, `emitAll`, `emitXs` | Nano/Expr/ExprSpec.lean:15, 227, 380, 411 | 3, 75, 2, 15 | the front end in the hypothesis `emitXs src = .ok o` |
| `LaySpec.layOk` (→ `go`, `word`, `tok`, `bar`, …) | Nano/Lexer/LaySpec.lean | ~200 | `emitXs`'s last check (Lean's offside rules, Testing/notes/LAYOUT.md). C's own check `C.l10` is proved equal to it (`LaySpec.l10_eq`, Nano/Lexer/LaySound.lean), but no theorem outside Nano/Lexer uses that; the headline gets `layOk` from `emitXs` (Testing/TRUST.md, LAYOUT) |
| `NoCap` | Nano/Expr/Entry.lean:25 | 1 | unfolds to `pOf` + `Sem κC` |
| `Sem`, `means`, `defMeanR`, `defMeanX`, `depthOf`, `κC`, `prim` | Nano/Main/SemCore.lean:186, 180, 160, 177, 166, 195, 44 | ~40 | reference semantics (G5 extension, TRUST) |
| `OpTab.row`, `OpOk`; `CmpTab.sem`, `CmpOk` | Nano/Base/OpTab.lean, Nano/Base/CmpTab.lean | 127 + 132 (whole files) | the operator / comparison tables: read by `Sem` (SemCore.lean:37-38 `binop`, :80 `ev`) and by `emitXs` (ExprSpec.lean `binX`, `emit`); columns `lean` / `sem` are statement-level. Not listed in TRUST_READ.md (measured before the tables existed) |
| `Finishes` | Nano/Expr/EntrySrc.lean:12 | 10 | copy of `CompileCorrect`'s conclusion |
| `Ev`, `EvB`, `EvL`, `progOf` | Nano/Expr/Correct.lean:11, 31, 40, 1260 | 20, 9, 3, 1 | in `nano_close`, `joint_close_dm` |
| `binV`, `prim` (Expr) | Nano/Expr/Eval.lean:17, 25 | 5, 11 | used by `Ev` |
| `mainX` | Nano/Expr/MachExpr.lean:15 | 1 | `NanoTiny.mainX` (bridge/Bridge/Real/NanoTiny.lean:23) is a verbatim copy, `Joint.mainX_eq` |
| `EmittedModel`, `DenotesMainV`, `MainDenotes` | Main/Joint.lean:214, 27, 228 | 12, 3, 2 | the conclusion's shape |
| `Close.envClose` (→ `groupsOf`, `genClose`, …) | bridge/Bridge/Close/Final.lean:25; Close/Gen.lean:81, 83 | 1 + several hundred | the model's environment (largest trusted definition outside con-leche) |
| `Close.renameProg` | bridge/Bridge/Close/Rename.lean:33 | 2 (+ `renN`/`renX`/`renDom`, 13) | |
| `Close.PreludeOk`, `PreOk` | bridge/Bridge/Close/Final.lean:349; Close/Gen.lean:152 | 3, 6 | the one external check |
| `Close.ProgCkN` | bridge/Bridge/Close/Gen.lean:198 | 2 | `nano_close_ckN` only |
| `tr`, `trName`, `trComp`, `splitDots`, `rootStr` | bridge/Bridge/Real/Tr.lean:38, 31, 28, 12, 18 | 8, 2, 2, 4, 5 | Expr → con-leche term (rc3 change, TRUST) |
| `encL` | bridge/Bridge/Real/NanoDen.lean:35 | 3 (+ ~15) | byte list → con-leche term |
| `Gen.genDef` | bridge/Bridge/Gen/Prog.lean:59 | 33 | δ clause |
| `FrontEndOk`, `DeclsMatch`, `normF`, `findDefn`, `leanVal`, `eqDefRhs`, `isMatcherName`, `unfoldM`, `betaF` | Main/JointLean.lean:91, 83, 78, 24, 42, 36, 47, 52, 67 | 3, 3, 2, 4, 4, 4, 3, 13, 9 | `nano_correct_lean` only |
| `Ref` | Nano/SelfHost/Cert/Rules.lean:12 | 1 | `Cert.sem_C` |
| `PC.all`, `Sh.mLean` | Nano/SelfHost/Cert/PC.lean (generated), Cert/OutSpec.lean:37 (generated) | — | `Cert.sem_C`: C's parsed source and its Lean function |
| con-leche `Denotes`, `Model`, `Env`, `Declaration`, `CvalParams`, `checkDecls`, `SetTheory`, `push` | dependency (con-leche @ 3b37939f) | — | trusted as con-leche's |
