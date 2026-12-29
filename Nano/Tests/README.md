# Nano/Tests — non-vacuity tests and audit witnesses

Not imported by the final theorems. `Nano/Main/REVIEW.lean` imports `AuditSpace` (a concrete work bound); the audit notes are
`Testing/notes/archive/NANO_V2_AUDIT.md`.

| file | contents |
|---|---|
| `OwnNV.lean` | `pOk` accepted by `o41` and linear; `pAlias` (read after consume) rejected: non-vacuity of the ownership stage |
| `FreeWitness.lean` | one program that frees, through every stage: `gOf5`, `sem5'`, `cert5`; its run on the RISC-V model: `AuditWitness.lean`, `free_applies` |
| `MainWitness.lean` | three small sources pass lexer, parser spec, `o41`, `g41` in the kernel (`stages`, `x1..`): `stage_ok`'s premises hold and Gen emits non-empty code |
| `MainCert.lean` | per-program meaning certificates: `srcRun ⟨x⟩ inp = some (f inp)` via `progEq`, `sem`, `cert` |
| `AuditSpace.lean` | audit A2: `spaceC_ex1_eq : spaceC Witness.x2 [5] = 16777328` (kernel run + `shiftInv`) |
| `AuditWitness.lean` | `C_correctLO` instantiated for `ex1` (`ex1_computes`, `ex1_compiles`, `ex1_applies`) |
| `OpenLets.lean` | the rule for open lets (`NumSpec.openP`) refuses everything that its version before 2026-12-28 refused (`openP_old`) |
| `SelfInCapFree.lean` | step A: push-free defs never report `cap` (`ev_nocap`, `Quiet`) |
| `SelfInQuiet.lean` | step B: the 253 push-free defs of C in the list `S` are quiet on all inputs (`quiet`) |
| `SelfInPath.lean` | step C: on `[]` no def reports `cap` (the push-reaching defs on the path by hand, `X<i>`; `CapFree.sem_nil`) |
| `NatEncTemplates.lean` | `#guard` checks at build time: the native encoder spec (`Nano/Run/NatEnc.lean`) accepts Gen's J templates and encodes a small whole program |
| `SelfInWitness.lean` | `selfIn_nonempty : Nonempty SelfIn` (the self-application theorems are not vacuous) |

Decisions: witnesses are kernel-checked (`decide +kernel`) where feasible; the parser run `C.y16 ts = a` is checked
natively only (Par1's layout puts tokens at word 184,384; one kernel `bget` there costs 28 s / 5.5 GB).
Hence `ex1_compiles` takes that run as a hypothesis, and `ex1_applies` takes `memoryNeeded ≤ workLength` (the
audit-finding-1 premise, discharged for `[5]` by `spaceC_ex1_eq`).
Check: `lake build Nano.Tests.SelfInWitness Nano.Tests.AuditWitness` (+ the rest of the folder).
