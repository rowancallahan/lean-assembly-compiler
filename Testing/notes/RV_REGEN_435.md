# RISC-V model REGENERATED with Sail 8fa3dcdcc (not the trusted model): Lean 4.35.0-rc3

Branch `keep_round1_rv-regen435`. Generated tree: branch `keep_round1_deps-rv-regen435` @`dc3e7a5e` (orphan, same layout as
`keep_round1_deps-rv-regen434` @`4cf120c8`, plus `MANIFEST.sha256`; `build_log.txt` is the serial build log). Nothing in the
generated files was edited by hand except the one-line banner. The repo's root `lean-toolchain`, `Spec/` and all proofs are untouched.
Data: `Testing/notes/rvregen435/`. Script: `Testing/riscv/gen/regen435/regen.sh`. Provenance: `Testing/riscv/gen/PROVENANCE.md`.

## 1. Generation
- **No Sail commit targets Lean 4.35.0-rc3.** `sail2` HEAD `8fa3dcdcc` (2026-12-01) still has `lean_version = "lean4:v4.34.1"`,
  `lib_default_rev = "v10"` (`src/sail_lean_backend/sail_plugin_lean.ml`). No Sail branch mentions 4.35. lean-sail has no 4.35 tag;
  its experimental branch `ps-experiment` (`c880ae6`, only `lean-toolchain` -> `v4.35.0`, not rc3) is not referenced by Sail.
- So: newest Sail + **TOOLCHAIN OVERRIDE** (separate, labelled step in `regen.sh`): after the banner, `regen.sh` asserts the generated
  `lean-toolchain` is `leanprover/lean4:v4.34.1` and replaces it with `leanprover/lean4:v4.35.0-rc3`. Nothing else is overridden;
  lean-sail stays at Sail's `v10` (`e4745c82`, asserted in `lake-manifest.json`).
- sail-riscv stays at `b7d1357` (same specification input as the trusted model). It generated without problems.
- `regen.sh` differs from `regen434/regen.sh` only in the revision/branch strings, the override block and the lean-sail assert.
- Sail `97aa617dc..8fa3dcdcc` is 11 commits, Lean-relevant ones: `a32092615` (datatype-splitting rewrite), `33f7e380f` (partition large
  variants by constructor-name prefix), `996bda46d` (size limit in the backend), `3e3be9332` (avoid if-then-else-if staircases),
  `e2f03a105` (execute function splitting), `8fa3dcdcc` (guarded patterns rewrite), `aa362d5b3` (issue 1850).
- Generation time/RSS were not measured (the cmake step ran inside `regen.sh` without `time`).

## 2. Exact commands and versions
`Testing/riscv/gen/regen435/regen.sh <workdir>` (see the file). Environment prerequisites installed by hand, outside the script:
`apt-get install opam z3 libgmp-dev time`, elan 4.5.0 (`--default-toolchain none`), `opam init --disable-sandboxing --bare`.
(The first run stopped at opam's `libgmp-dev` prompt; the workdir and switch were wiped and the script rerun from scratch.)

| item | value |
|---|---|
| Sail | `rems-project/sail` `sail2` @ `8fa3dcdccdf5c299c7c73fdb1e1dfbeac2678bd0` (`sail --version`: 0.20.3) |
| sail-riscv | `b7d13572fcd4a87d0999eb6303652cd05a47881e` |
| lean-sail | tag `v10` = `e4745c82fe329f162700020dcd31da6b342473b9` |
| base | `opencompl/sail-riscv-lean` @ `51c635c460125ac87955d061fcd902ce03b8011f` |
| toolchain | `leanprover/lean4:v4.35.0-rc3` (override; Sail emitted v4.34.1) |
| OCaml / opam | OCaml 5.2.1, dune 3.25.0, zarith 1.14, menhir 20260209, lem 2026-05-01, linksem 0.8; opam 2.1.5; Z3 4.8.12; cmake 3.28.3 |
| cmake flags | `-DDOWNLOAD_CLI11=OFF -DDOWNLOAD_ASIO=OFF -DDOWNLOAD_JSONCONS=OFF` (as in 434) |
| `Testing/scripts/model_hash.sh` | `5a5cbf38c8df21b822fb0d2cbb3351016b96c90829597a23a9007c5b7b85ab29 161` |

## 3. Build on Lean 4.35.0-rc3 (serial, one `lake build <module>` at a time)
`Sail` (lean-sail) plus all 160 `LeanRV64D.*` modules and the root `LeanRV64D`: **161 `lake build` calls, all exit 0, 0 errors, 0 `sorry`**.
Total 493 s. Peak RSS 2.8 GB. Heavy modules (time / peak RSS): `InstsEnd` 165 s / 2.8 GB, `PlatformConfig` 58 s / 2.1 GB,
`Defs` 41 s / 2.4 GB, `HexBits` 8 s / 1.7 GB, `HexBitsSigned` 7 s / 1.7 GB, `ZicsrInsts` 6 s; the rest under 4 s. Data: `rvregen435/build_model_435.tsv`
(columns: module, seconds, max RSS KB, exit), full log `build_model_435.log.gz`. The same tree also builds with 0 errors on 4.34.1.

**Finding: the 434 regenerated model does not build on 4.35.0-rc3.** `LeanRV64D.Defs` fails:
`tag for constructor 'LeanRV64D.instruction.VIMCTYPE' is too big, this is a limitation of the current runtime`, then 97 follow-on
errors (`instruction.ctorElim` noncomputable). rc3 rejects the single `instruction` inductive with its huge constructor count. The 435 output
passes because Sail's new datatype partitioning (`33f7e380f`) splits `instruction` into `instruction_A..` sub-types. The 434 model was not patched
(head of the log: `rvregen435/build_434model_on_rc3_head.log`; only its `lean-toolchain` was changed for this trial).

## 4. Definition-level comparison (normalized `NDump.lean`, as RV_REGEN_434 §3)
Because the 434 model cannot be built on rc3, three dumps are compared: **435 on rc3**, **435 on 4.34.1** (same generated tree, only
`lean-toolchain` set back to 4.34.1) and the existing **434 on 4.34.1** (`rvregen434/ndump_434_regen.tsv`). The `NDump` run prints a
Lean runtime backtrace after the rows (`unreachable @ extractMainModule`); only the 5-column rows are kept. All rows were written before it.

| comparison | isolates | same | changed | only old | only new |
|---|---|---|---|---|---|
| 434@4.34.1 vs 435@4.34.1 (`ncmp_sail.*`) | Sail change `97aa617dc..8fa3dcdcc` | 10,234 | 36 (0 type-only; 13 T, 5 TV, 18 V) | 2,471 | 2,552 |
| 435@4.34.1 vs 435@rc3 (`ncmp_toolchain.*`) | toolchain 4.34.1 -> 4.35.0-rc3 | 12,440 | 382 (all value) | 0 | 0 |
| 434@4.34.1 vs 435@rc3 (`ncmp_total.*`) | both | 9,873 | 397 (379 V, 13 T, 5 TV) | 2,471 | 2,552 |

(12,741 constants in the 434 dump, 12,822 in both 435 dumps.)

**Sail-change differences, by cause** (all but 36 changed constants are the `instruction` datatype split):
| class | # | cause |
|---|---|---|
| only in 434: `instruction.*` (ctors, `casesOn`, `rec`, `noConfusion`, `sizeOf_spec`, `ctorIdx`, ...) | 2,118 | `instruction` was one inductive; now partitioned (`33f7e380f`, `a32092615`) |
| only in 434: per-instruction `execute_X` functions | 353 | execute function splitting (`e2f03a105`); replaced by 20 `execute_Make_instruction_*` helpers plus the dispatch |
| only in 435: `instruction_<part>.*` (`instruction_A`, `_C`, `_F`, `_S`, `_V`, `_Z`, `_M`, ... types and their ctors/aux) | 2,292 | same split |
| only in 435: new top-level `instruction` wrapper (120) and BEq/Repr instances for the parts (`instBEqInstruction_A..`) | 120 + 120 | same split |
| only in 435: `execute_Make_instruction_*` | 20 | execute splitting |
| changed: `instruction`, `.rec/.casesOn/.ctorElim/.noConfusion/...`, `instInhabitedInstruction.default`, `instReprInstruction.repr` | 12 | `instruction` now has one constructor per part |
| changed: `ExecutionResult.*`/`Step.*` `sizeOf_spec` | 15 | the constructor argument type `instruction` changed |
| changed: `execute`, `encdec_{forwards,backwards}{,_matches}`, `encdec_compressed_*`, `assembly_forwards{,_matches}`, `is_lpad_instruction` | 9 | dispatch over the partitioned type (also `3e3be9332`, `8fa3dcdcc`) |

Not proved equal in the kernel: the changed `execute`/`encdec`/`assembly` functions are rewritten by Sail; no bisimulation against 434 was checked.
No other function body changed between the two Sail revisions in the normalized dump.

**Toolchain differences** (435 on rc3 vs 4.34.1, 382 values, all in the same constant set):
161 `T.noConfusion` + 161 `T.noConfusionType` (generated by Lean itself; both are 1:1 for every enumeration/inductive), 10 `beq` instance bodies, and 50
other function values (`encdec_*`, `execute_Make_instruction_*`, `pmpCheck`, `pt_walk`, `read_vreg`, `valid_*`, `prop_*`, `loop`, ...). I did not
diagnose the 50 function-level changes; they come from the compiler/elaborator and not from the Sail input (same generated text on both sides).
Constant names and types are identical (0 added, 0 removed, 0 type changes).

## 5. Open items
- 4.35.0-rc3 is a release candidate; 4.35.0 final may differ. Re-run `regen.sh` with the final toolchain string, or with a Sail that targets 4.35.
- The repo's proofs (`Riscv/Steps`, `sail_eval`) were not built against this model (out of scope; root toolchain not bumped). The `instruction` split
  and the `execute` restructuring will change them.
