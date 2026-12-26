# Testing

Gates, scripts and records; not proofs (nothing here is imported by a headline theorem).

* `scripts/`: `main_checks.sh` (THE merge gate: headline build + axioms + leanchecker, bridge, root, self-hosting, light
  fuzz, front end), `selfhost_gate.sh` (self-hosting: regeneration, RISC-V and ARM fixpoints, cross matrix),
  `review_axioms.sh` (+ `review_axioms.txt`, pinned axioms of the REVIEW theorems), `generated.py` (+ `generated.sha256`,
  committed generated files: generators, inputs, staleness check), `spec_check.sh` (Spec/ hash pin), `model_hash.sh`,
  `sorry_scan.sh`, `deadcode.sh`, `lean_run.sh`, `subset_check.sh`, `archive/` (dead one-shot tooling: `stages/` of the 2026-11-20 reorganization, `reorg_move.py`, the Lean 4.34 `chain434_roots.py` / `axioms434.lean`).
* `nano/v2self/`: the self-compile fixpoint (`boot/fixpoint.sh`: B1 → B2 = committed B2.bin, B3 = B2), C as one source
  file (`self_S.lean`), certificate and source-link generators (`cert/`, `srclink/`), native ARM (`native_arm/`),
  native x86-64 test (`native_x86/`), rv2arm (`arm/`), fuzzers (`fuzz/`), examples.
* `nano/expr/`: the Expr side channel tools (Lean-side export, generators of `Nano/Expr` data, E/D checks).
* `denotes_real/`: con-leche-side runs: the prelude check `check_prelude.sh` (THE one external check), `CloseE2E.lean`,
  the prelude source `TinyG.lean` / `tinyg.ndjson`, probes.
* `programs/kernels/`: 28 small user-style nano programs with input/output cases, natural spellings, and the runner
  `run_kernels.py` (RISC-V = ARM = x86-64 = Lean `#eval` = Python model; `KERNELS=1` step of `main_checks.sh`; notes/KERNELS.md).
* `riscv/gen/`: provenance and tools of the regenerated RISC-V model. `bench/`, `setup/`: benchmarks, box setup.
* `x86/`: the opt-in x86-64 back end on Kraken: the PROPOSED Spec file `x86/Spec/X86/Kraken.lean` (pending owner review, not under `Spec/`), the proofs `x86/X86K/` (translator source `JX86*.lean` is nano code), decoder tests `x86/check/`; built only by `../Main/lakefile-x86.toml` (`x86/README.md`). Native test: `nano/v2self/native_x86/`.
* `TRUST.md`: the trust statement of the main theorem. `notes/`: STATUS, ROADMAP, TRUST, TRUST_READ, DESIGN, CONSOLIDATION, ARCHIVE (removed pieces and branch-only notes), X86_PLAN / X86_STATUS, TABLES, STRUCTURE_2, SCALAR_FREE, ALIAS_BUG, FEATURE_BLOCKERS;
  `notes/archive/` (older notes, moved unchanged).

Kind: test, proof and spec (`x86/` only: `X86K/`, `Spec/X86/Kraken.lean`) and **code** (scripts). Running code here: the x86 translator `x86/X86K/JX86.lean`, `JX86Top.lean` (nano source), `nano/v2self/arm/rv2arm.lean` (the rv2arm translator, nano),
`nano/v2self/boot/BootPrelude.lean` (trusted bootstrap prelude), `nano/v2self/run/` (runtime: `nanorun.c`, `shim/`),
and every `.py` / `.sh` (gates, generators, fuzzers, cross checks; 171 files, 11,821 lines by `git ls-files '*.py' '*.sh'` over the whole repo, 2026-12-10). Generated:
`nano/v2self/self_S.lean`, `self_S_input.txt` (`scripts/generated.py`).

| kind | files | lines |
|---|--:|--:|
| code | 4 | 472 |
| spec | 1 | 278 |
| proof | 29 | 4,434 |
| test | 157 | 11,726 |
| total | 191 | 16,910 |

The per-kind split is an older count; total now (`git ls-files 'Testing/*.lean'`, 2026-12-10): 191 files, 16,941 lines.
