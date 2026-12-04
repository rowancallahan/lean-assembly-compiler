# Testing

Gates, scripts and records; not proofs (nothing here is imported by a headline theorem).

* `scripts/`: `main_checks.sh` (THE merge gate: headline build + axioms + leanchecker, bridge, root, self-hosting, light
  fuzz, front end), `selfhost_gate.sh` (self-hosting: regeneration, RISC-V and ARM fixpoints, cross matrix),
  `review_axioms.sh` (+ `review_axioms.txt`, pinned axioms of the REVIEW theorems), `generated.py` (+ `generated.sha256`,
  committed generated files: generators, inputs, staleness check), `spec_check.sh` (Spec/ hash pin), `model_hash.sh`,
  `sorry_scan.sh`, `deadcode.sh`, `lean_run.sh`, `subset_check.sh`, `stages/` (the 2026-11-20 reorganization tooling).
* `nano/v2self/`: the self-compile fixpoint (`boot/fixpoint.sh`: B1 → B2 = committed B2.bin, B3 = B2), C as one source
  file (`self_S.lean`), certificate and source-link generators (`cert/`, `srclink/`), native ARM (`native_arm/`),
  rv2arm (`arm/`), fuzzers (`fuzz/`), examples.
* `nano/expr/`: the Expr side channel tools (Lean-side export, generators of `Nano/Expr` data, E/D checks).
* `denotes_real/`: con-leche-side runs: the prelude check `check_prelude.sh` (THE one external check), `CloseE2E.lean`,
  the prelude source `TinyG.lean` / `tinyg.ndjson`, probes.
* `riscv/gen/`: provenance and tools of the regenerated RISC-V model. `bench/`, `setup/`: benchmarks, box setup.
* `TRUST.md`: the trust statement of the main theorem. `notes/`: STATUS, ROADMAP, TRUST, DESIGN, CONSOLIDATION;
  `notes/archive/` (older notes, moved unchanged).

Kind: test and **code** (scripts). Running code here: `nano/v2self/arm/rv2arm.lean` (the rv2arm translator, nano),
`nano/v2self/boot/BootPrelude.lean` (trusted bootstrap prelude), `nano/v2self/run/` (runtime: `nanorun.c`, `shim/`),
and every `.py` / `.sh` (gates, generators, fuzzers, cross checks; 123 files, 10,777 lines). Generated:
`nano/v2self/self_S.lean`, `self_S_input.txt` (`scripts/generated.py`).

| kind | files | lines |
|---|--:|--:|
| code | 2 | 258 |
| test | 146 | 10,153 |
| total | 148 | 10,411 |
