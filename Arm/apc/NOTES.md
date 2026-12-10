# Arm/apc notes: DeepMind's AArch64 semantics (facts about their repository and model)

Source: github.com/google-deepmind/code-verification at b0f729a. Nothing of theirs is copied into this repo;
`Arm/apc/lakefile.toml` and `Main/lakefile-arm.toml` require their `arm64` package by path (a clone next to the repo,
`/home/user/deps/code-verification`). What this repo proves on the model: `README.md`, `Blocks/NOTES.md`.
Sections 1 and 2 were measured on their checkout at b0f729a (2026-11-14) and quote their files.

## 1. Facts about their repo
- LICENSE (top level): "All code is licensed under the Apache License, Version 2.0", Copyright 2026 Google LLC.
  Exceptions listed there: `third_party/hashbrown-0.17.1` (MIT), `third_party/libsignal` (AGPL-3), ELF binaries containing
  MIT code. `arm64-semantics/LICENSE` is the full Apache-2.0 text (202 lines). So depending on or vendoring
  `arm64-semantics/Arm64` is permitted under Apache-2.0 conditions (keep license + notices, state changes).
  This is my reading of the files, not a legal review.
- Lean: `leanprover/lean4:v4.34.0` (root and `arm64-semantics`).
- Dependencies: package `arm64` (`arm64-semantics/Arm64/lakefile.toml`): NONE (no Std package, no Mathlib).
  `prooflib` requires only `arm64`. Mathlib comes in only at the repo root via VCVio (crypto game definitions) and dylean.
- Layout (`arm64-semantics/`): `Arm64/Trusted` (TCB, definitions only), `Arm64/Testing` (66 files, 33,007 lines),
  `ProofLib` (untrusted: tactics, symbolic execution, separation logic; 315 files, 184,747 lines),
  `VerifiedLibraries` (209 files, 118,338), `CaseStudies` (64 files, 52,859), `tools` (Rust). Repo root: `LibsignalBinary`,
  `Computational`, `Symbolic`.
- Trusted semantics, `wc -l` (comments included; 16,767 lines in `Arm64/Trusted`):
  | part | files | lines |
  |---|---|---|
  | ISA: Syntax 631, Decode 1299, Memory 397, State 689, Float 793, Eval 3072, Semantics 285 | 7 | 7,166 |
  | Syscalls (model of 31 Linux syscalls) | 27 | 2,774 |
  | Process (ELF parse/load, `ElfRunsTo`) | 7 | 1,715 |
  | Object (relocatable objects, placement) | 3 | 1,276 |
  | Spec (SepLogic 581, Hoare 525, Rust/alloc contracts) | 9 | 1,967 |
  | Surface (spec DSL elaborators) | 6 | 1,779 |
- Build on this box (4 cores, 15 GB, no swap): `lake -d Arm64 build` (trusted semantics, incl. native precompile):
  192 jobs, 50 s wall, peak RSS 1.07 GB. `lake -d ProofLib build` (program logic, on top of the built `arm64`):
  757 jobs, 761 s wall, peak RSS 6.0 GB (sum over parallel lean/clang processes, 5 s sampling).

## 2. The semantics (quotes from `Arm64/Trusted/ISA/*.lean`)
State (`State.lean`): one record, total functions, no monad.

    structure State where
      regs : RegFile          -- regs : BitVec 5 → BitVec 64   (x0..x30; index 31 unused)
      vregs : VRegFile        -- BitVec 5 → BitVec 128
      sp pc : BitVec 64
      pstate : PState         -- n z c v : Bool
      mem : Memory
      status : ExecStatus     -- Running | Halted | Exited c | Signaled s | Panicked | OutOfMemory | Exception msg ...
      tpidrEl0, fpsr, brk, fs (file system), oracle, exclFails, trace, symtab, sigActions, physMemAvail, ...

Register access distinguishes xzr / sp syntactically in the decoded instruction:

    def readReg64 (s : State) (r : Reg) : BitVec 64 :=
      match r with | .gpr idx => if idx == 31#5 then 0#64 else s.regs.read idx | .sp => s.sp | .xzr => 0#64

Memory (`Memory.lean`): byte cells with optional permission.

    structure Perm where r w x : Bool; lazyFree : Bool := false; anon : Bool := true
    structure Memory where cells : BitVec 64 → Option (Option Perm × BitVec 8)
    def read8 (m) (addr) : BitVec 8 := match m.cells addr with | some (_, b) => b | none => 0#8
    def canRead  m addr n := m.allPerm (·.r) addr n && m.allNoLazyFree addr n
    def canWrite m addr n := m.allPerm (fun p => p.w && !p.x) addr n      -- W^X: executable bytes are never writable
    def canExec  m addr n := m.allPerm (·.x) addr n

Loads/stores check permission and otherwise set a fault status (no exception vector, no alignment requirement on data):

    def execStr size rt addr s := if !checkAddrSPAligned s addr then s.setStatus (.Exception "SP alignment fault") else
      let (ea, wb) := evalAddrMode s addr
      if !s.mem.canWrite ea size.bytes then s.setStatus (.Exception "permission fault") else ... writeSized ... advancePC

Fetch/decode (`Semantics.lean`, `Decode.lean`): from memory, every step.

    def decode (w : BitVec 32) : Option Instr            -- Instr: inductive AST, 467 instructions per their README
    def fetchMem (prog : Program) (m : Memory) (pc : BitVec 64) : Option Instr :=
      if (prog.externAt? pc).isSome then none else if pc.toNat % 4 ≠ 0 then none
      else if !m.canExec pc 4 then none else decode (m.read32 pc)

Execution: a pure function per instruction, e.g.

    | .b offset => s.setPC (s.pc + offset)
    | .ret rn => s.setPC (s.readReg64 rn)
    def execAddSubShift w op rd rn rm shift amount s :=
      let (res, optPs) := evalAddSub w op (s.readReg w rn) (shiftVal w (s.readReg w rm) shift amount) none
      let s1 := s.writeReg w rd res; (match optPs with | some ps => s1.setPState ps | none => s1).advancePC

Step relation (deterministic; `prog` carries hooks for extern functions and the `svc` handler):

    inductive Step (prog : Program) : State → State → Prop where
      | exec (h_run : s.status = .Running) (h_fetch : prog.fetchMem s.mem s.pc = some inst) : Step prog s (prog.evalInst inst s)
      | halt_unmapped (h_run) (h_fetch : ... = none) (h_ext : prog.externAt? s.pc = none) : Step prog s { s with status := .Halted }
      | extern ... | extern_fault ...
    inductive Steps (prog) : State → State → Prop      -- reflexive-transitive closure

Whole-program statement (`Process/Semantics.lean`):

    def ElfRunsTo (elfBytes : List (BitVec 8)) (pre : ProcessInputs → Prop) (post : ProcessInputs → ProcessOutcome → Prop)
        (oom := fun _ _ => False) (prog : Program := Program.pureMem) : Prop :=
      ∃ img, ElfImage.parse elfBytes = .ok img ∧ ∀ inputs, pre inputs →
        ∃ s0, img.loadState inputs = .ok s0 ∧ ProcessRunsTo prog s0 (post inputs) (oom inputs)
    -- ProcessRunsTo = ProcessTerminates (exits with an outcome satisfying post) ∧ ProcessPartialRunsTo (every reachable
    --   state is terminated-with-post, or OOM, or Running with a next step)

Function-level statement (`Spec/Hoare.lean`): `subroutine_ok prog entry spec := ∀ x R s0, s0.pc = entry → Running →
(s0.mem ⊨ spec.pre x s0 ∗ R) → sp aligned → reaches_outcome ...` (separation-logic frame `R` built in).
Scope: user mode only. No exception levels, no system registers, no MMU; a fault is a status value.

## 3. Later sections

Sections 3 to 5 and the round-2 log of this file described the first prototype (`Apc/Inst.lean`, `Apc/Stack.lean`,
`Apc/AgreeAll.lean`, the Sail bridge, `test/`, `stage.sh`) and builds under Lean 4.34. Those files are removed, so
the sections were cut; git history has them, and Testing/notes/ARCHIVE.md lists how to recover the removed trees.
