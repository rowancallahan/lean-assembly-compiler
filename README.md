# lean-assembly-compiler

> **Trust note:** the theorems are relative to machine models (Sail RISC-V, DeepMind ARM) turned into Lean by tools
> that are partly experimental. Read [Testing/notes/TRUST.md](Testing/notes/TRUST.md) and
> [Testing/TRUST.md](Testing/TRUST.md) before citing a result.
>
> **Removed pieces** (compiler #1, Sail ARM, `Legacy/`, spikes, generated dumps) and how to recover each:
> [Testing/notes/ARCHIVE.md](Testing/notes/ARCHIVE.md).

**nano**: a strict subset of Lean 4 (toolchain 4.35.0-rc3), and C, a compiler for it written in that subset, which
compiles itself (B2 = B3 byte for byte). C is proved correct against Sail RISC-V (RV64) and DeepMind AArch64, and the
emitted program is given a meaning in con-leche's set-theoretic model of Lean (`Denotes`).

| Folder | Contents |
|---|---|
| `Spec/` | what is proved: byte encodings, machines, `CompileCorrect` / `CompileRuns` (frozen: `Spec/FROZEN.sha256`) |
| `Nano/` | the compiler C (one folder per stage, source and proof together) and the support it builds on; `Nano/README.md` |
| `bridge/` | separate Lake package: nano's `Ev` ↔ con-leche's `Denotes` (the model side of the headline); `bridge/README.md` |
| `Arm/` | AArch64 on DeepMind's model (`apc/`); `Arm/README.md` |
| `Main/` | the headline theorems (`Joint.lean`, `JointLean.lean`, `JointCloseDM.lean`); `Main/README.md` |
| `Testing/` | gates and scripts (`scripts/main_checks.sh`), the self-compile fixpoint (`nano/v2self/`), notes |

## MAP: how the headline theorem flows through the folders

`Joint.nano_theorem` (Main/Joint.lean) says: if `emitXs src = .ok o` and the prelude fact `Close.PreludeOk` holds, there
is a con-leche model `S` of the emitted program such that every compiled run that starts correctly, has enough memory
and does not hit the capacity (`NoCap`) ends with an output `out`, main denotes `out` in `S`, and the machine writes it.

1. **Statement words.** `Spec/` (machines, `StartCorrect`, `CompileCorrect`, `memoryNeeded`); `Nano/Expr/ExprSpec.lean`
   (`emitXs`), `Nano/Expr/Entry.lean` (`NoCap` → `Nano/Main/SemCore.lean` `Sem`), `Nano/Expr/EntrySrc.lean`
   (`Finishes`); `bridge/Bridge/Close/Final.lean` (`PreludeOk`, `envClose`); `Main/Joint.lean` (`EmittedModel`).
   Full list with file:line: Testing/notes/TRUST.md.
2. **Front end, source → Expr → `Ev`.** `Nano/Lexer` → `Nano/Parser` (`ParSpec`, layers ParRun/ParInv) →
   `Nano/Ownership` → `Nano/Expr` (`emitXs`, `Ev`, `eval_emit`: the emitted Expr evaluates as `Sem` says).
3. **Back end, `Ev` → machine run.** `Nano/Codegen` (Gen's words) → `Nano/Run` (Gen's code on the J machine, then a
   target) → `Nano/Main` (`C_correct_on`). RISC-V: `Nano/Main/RvTop.lean` `C_correctLO` (+ `Nano/Base/Riscv` step lemmas,
   root package with the Sail RV model). ARM: `Arm/apc/Blocks/ArmDMRelease.lean` `C_correct_native_release_armDM`,
   plugged in by `Main/JointCloseDM.lean`.
4. **Model side, `Ev` → `Denotes`.** `bridge/Bridge/Real` (`tr`, `encL`, the typing engine) → `bridge/Bridge/Gen`
   (records of a program) → `bridge/Bridge/Close` (`close_prog`: one prelude acceptance, no per-program checker run).
5. **Self-hosting.** `Nano/SelfHost` (generated certificate `Cert.sem_C` + source link), `Nano/Main/REVIEW.lean` (the
   RISC-V and self-compilation theorems, axioms pinned by `Testing/scripts/review_axioms.txt`).

## Build and check

```
lake build                          # root: Spec, Nano (needs the Sail RV model at ../deps/sail-riscv-lean-435)
(cd Main && lake build Joint JointLean)   # the headline (needs bridge/.lake/packages/con-leche)
Testing/scripts/main_checks.sh      # the merge gate (ROOT=1 for the root steps, ARM=1 for JointCloseDM)
```

For agents: `Testing/notes/STATUS.md` (current state, gates), `Testing/notes/ROADMAP.md` (owner's rules),
`Testing/notes/TRUST.md`, `Testing/notes/DESIGN.md` (index of design notes; older notes in `Testing/notes/archive/`).
**Removed in consolidation (2026-12-04)** (compiler #1, the Sail ARM model and proofs, `Legacy/`, spikes, generated dumps):
[Testing/notes/ARCHIVE.md](Testing/notes/ARCHIVE.md) lists each with the last commit containing it and a recovery command.
