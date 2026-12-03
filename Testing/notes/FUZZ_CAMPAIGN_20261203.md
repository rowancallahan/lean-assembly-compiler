# Fuzz campaign 2026-12-03 (SON-FUZZBIG), ~40 min, 4 cores, branch keep_round1_fuzzbig (from keep_round1_final-green)

Compiler and proofs untouched. Binaries: green's `B2.bin`, `native_arm/GA_arm.bin`; shims, `jarm_rv.bin`, `GA_rv.bin` built as in main_checks.sh. Logs: `Testing/nano/v2self/fuzz/results/campaign_20261203/log_*.txt`.

## Totals (all runs stopped at the timebox; unfinished seeds are not counted)
| check | what | volume | result |
|---|---|---|---|
| nano vs Lean `#eval` (fuzz_syntax + lean_check, strict) | seeds 101-104 (NV400/NM200), 111 (2500/500); 112-116 killed | 5 seeds, 3040+4x~640 generated; 471 accepted valid + 5x40 G5 + 14 accepted mutants, ~2000 QEMU runs | 1 FAIL (below), rest 0 |
| prec_fuzz (10 ops incl. `/0`, `%0`, `^^^`, vs Lean precedence) | seeds 201-203 | 4500 chains (3190 Lean-accepted, 3094 nano-accepted) | 0 mismatches |
| fuzz_jarm (RV vs translated A64 vs GenArm; families gen/arith/calls/big) | seeds 301,302 x300; 311 x800 (4 fam); 312 x800 (gen, arith, calls) | 8000 cases | 0 alarms |
| fuzz_native (B2 RV vs GA_arm A64, same families, also GA_rv = GA_arm bytes) | seeds 501,502 x300; 511 x800; 512 x800 (3 fam) | 8000 cases | 0 alarms |
| J-level divu/remu (divrem_j) | seeds 401-405, 3144 pairs each (incl. x/0, x%0, 2^53 edges) | 15720 pairs x 2 ops | all PASS (RV = translated = model) |

## NOT run
- **qfuzz.py (nano vs Sem reference on QEMU)**: needs `Nano.Main.Sem` built, which needs the root package and `../deps/sail-riscv-lean-435`. That is not in this checkout (slot 6 / S5). Stopped rather than fetching other repos. Replacement for RV-vs-ARM: fuzz_native + fuzz_jarm above (no Sem verdict).
- `lake env lean` in lean_check cannot run at repo root without the dep: harness shim (a `lake` wrapper = `LEAN_PATH` with a standalone-built `Nano.Main.Prelude`, which has no imports). Not committed.
- Installed for this: `apt qemu-user qemu-user-static gcc-aarch64-linux-gnu`, elan + Lean 4.35.0-rc3.

## Findings
1. `lean_check` seed 111: `FAIL ('LAYOUT','mut',214)`: nano accepted a mutant that Lean rejected with a layout-class parse error. Program: `results/campaign_20261203/seed111_mut214.lean` (it contains `/--` docstring with an embedded `-- if` line, `/- -/` nesting and `private`). Classification: **strictness (nano accepts, Lean rejects), not a miscompile**: nano's outputs on it matched on all 3 inputs. **Unconfirmed standalone**: compiled alone (with `import Nano.Main.Prelude`) Lean gave only a warning, no error, so the failure may depend on the 100-per-file batch context (harness/layout artifact). I did not minimize further (timebox). Needs a rerun of `lean_check.py` on seed 111 (`fuzz_syntax.py DIR 111 2500 500`) to settle.
2. No ALARM / FAIL / MISMATCH from any other check.

## Harness notes
- No flakiness seen (no hangs/crashes). Throughput is sensitive to 4 concurrent tracks on 4 cores; seed 111 at 2500/500 took ~25 min under load.
- The generator is mostly rejected by B2 (~65-75% rejects in jarm/native `gen`; fuzz_syntax: ~2200 of 3040 'old-rejects'), so effective accepted volume is a third of the numbers above.
