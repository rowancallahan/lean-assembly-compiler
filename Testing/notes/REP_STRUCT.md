# REP-STRUCT: the parser invariant as a structure

Branch `keep_round1_repstruct`, base `keep_round1_final-green` @ 752ec3d0. Source: `Testing/notes/review/parser-inv.md` §3.1, §3.4.

## What changed

`ParInv.Rep` (`Nano/Parser/ParInvState.lean`) was a 14-way `∧` chain, `ParInv.RepZ` (`ParInvDefs.lean`, `Rep` without the
task stack, between defs) a 13-way one. Both are now `structure … : Prop` with the same field names:

| field | content | was |
|---|---|---|
| `tokens` | `TokensAt h ts` | `.1` |
| `tsLen` | `ts.length < 2 ^ 24` | `.2.1` |
| `status` | `h[0]` = 1 running / 2 accepted | `.2.2.1` |
| `toks` | `TokAt h (bget h 3) st.toks` (cursor) | `.2.2.2.1` |
| `nx` | `h[11] = st.nx` | 4 × `.2`, `.1` |
| `binds` | `BindsRep h st.binds` | 5 × |
| `defs` | `DefsRep h st (inDefF fs)` (`RepZ`: `false`) | 6 × |
| `arena` | `ArenaRep h st.arena st.vals` | 7 × |
| `ty` | pending shape code `h[25]` | 8 × |
| `stash` | stashed name `h[29]` | 9 × |
| `arm` | `h[30] = b01 st.arm` | 10 × |
| `sslot` | `h[32] = st.sslot` | 11 × |
| `out` | `OutRep h ts st.out` | 12 × |
| `tasks` | `TasksRep h st.arena fs` (`Rep` only) | 13 × `.2` |

In the 33 `ParInv*` files that use them (no other file mentions `ParInv.Rep`):

- positional projections on a `Rep`/`RepZ` → field names (`R1.2.2.2.2.2.2.2.1` → `R1.arena`);
- 25 `obtain ⟨rT, rts, …14 names…⟩ := r` → `have rT := r.tokens; …` (same names, all kept: some are used only by `omega`);
- 26 anonymous-constructor builds `⟨…14 terms…⟩` → `{ tokens := …, tsLen := …, … }` (terms unchanged, `?_` holes kept).

Nothing else in the proofs changed. Not touched: `Spec/`, vendor models, compiler sources (Par1, …), `Main/`, headline
statements. `Rep` is proof-side: no `Spec/` file, no `Main/*.lean`, no generated file and no pinned-axiom list mentions it.

Cost of a new `St` field / heap cell now: one field in `Rep` (and `RepZ`), one `field := …` line in each of the 26 builds
(Lean reports every build that misses it by name: "Fields missing: …"), nothing at any read site.

## Numbers

| | before | after |
|---|---|---|
| lines with `.2.2` in `Nano/Parser/ParInv*` | 270 | 136 |
| lines with `.2.2` in `Nano/Parser` (all) | 508 | 374 |
| projection chains of depth ≥ 3 in `ParInv*` | 280 | 125 |
| compile time, the 39 `ParInv*` files from `ParInvState` down, one at a time (`lean`, 2 runs each) | 73.3 s, 74.4 s | 69.6 s, 72.6 s |

Compile time: no real change.

The remaining 136 are not `Rep`: they read the component relations, which are still `∧` chains — `ArenaRep` (`rA.2.2.1`,
36 chains), `TokensAt` (`rT.2.2.2`, 25), `DefsRep` (6 + 8 nine-name `obtain`s), `RowRep`, `TokL`, `FrameArgs` results,
plus `NumP*`/`ParRun*` (238 lines, other relations).

## Not done (listed, as asked)

1. **Layout literals** (review §3.4). No existing lemma makes this free: `Par1.d1 … d15` are plain `def`s with no simp/unfold
   set, the literals feed `omega` directly, and the two most used derived numbers have no name in Par1 (which must not
   change). Occurrences in `ParInv*` (word matches / files):

   | literal | meaning | count | files |
   |---|---|---|---|
   | 184384 | `d9 + d10` (hash buckets start; everything below is "low") | 93 | 16 |
   | 147520 | `d7` | 87 | 13 |
   | 4096 | `d4` = `d10` = `d12` (also the parameter-area offset in `d7 + 4096`) | 149 | 26 |
   | 8192 | `d15` (also the shape-table offset in `d7 + 8192`) | 87 | 15 |
   | 185408 | `d11` | 62 | 8 |
   | 12352 | `d3` | 36 | 10 |
   | 155712 | `d7 + 8192` | 25 | 9 |
   | 180288 | `d9` | 24 | 8 |

   Needs: proof-side names for the derived numbers, a `simp`/`omega` front end that unfolds them, then the rewrite.
2. **`DefsRep`, `ArenaRep`, `TokensAt` as structures** — same recipe, would remove most of the remaining 136 lines.
   `DefsRep` has an `if inDef then … else …` conjunct that proofs open with `simp only [ite_true]`; that field stays as is.
3. The 26 builds are still 14 lines each of "same as before, framed". A `Rep.frame`-style lemma (agreement on the cells
   read ⇒ `Rep` again) would make a new field cost one proof instead of 26 lines.

## Verification

Machine: 4 cores, 15 GB, Lean 4.35.0-rc3, no `../deps/sail-riscv-lean-435` (so no root package: `ROOT=1` not possible).

- `cd Main && lake build Joint JointLean`: green before (958 jobs, 15 min from empty) and after (958 jobs, 55 s incremental).
- `Testing/scripts/main_checks.sh`: see the table below.

| step | result | detail |
|---|---|---|
| generated | PASS | [0s]  generated files: 222 inputs/outputs as recorded |
| spec | PASS | [0s]    Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS | [1s]  Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker | PASS | [919s]  leanchecker --fresh Joint, JointLean: exit 0 |
| nocap | PASS | [1s]  ExprSpec.noCap_iff builds; axioms [propext, Classical.choice, Quot.sound] |
| bridge | PASS | [258s]  bridge/: lake build BridgeReal: exit 0 |
| close_e2e | PASS | [31s]  CloseE2E: 16/16 fragments all true; PreOk true (prelude, closePre) |
| arm | SKIP | JointCloseDM + ApcSrc/BlocksSrc + leanchecker --fresh JointCloseDM: S5 (Main/lakefile-arm.toml); set ARM=1 to run here |
| x86 | SKIP | x86-64 back end on Kraken (Main/lakefile-x86.toml, native x86-64 self-host): set X86=1 to run here |
| rv | SKIP | RISC-V headline JointCloseRV.nano_theorem_rv (root package, Sail RV model): slot 6; set ROOT=1 to run here |
| root | SKIP | full root build + CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness + review_axioms: slot 6; set ROOT=1 to run here |
| selfhost | PASS | [93s]  SELFHOST GATE PASSED |
| fuzz_lean | PASS | [141s]  widen_probe: 79 probes on rv arm, 0 FAIL, 5 narrow |
| fuzz_qemu | PASS | [45s]  qfuzz seed 20261203 n 150 nin 3: OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | [26s]  PASS remu: 344 pairs (RISC-V = translated A64 = model) |
| mathlib | SKIP | nano math library (NanoLib build, axioms, MathE2E, math_diff): needs ../deps/sail-riscv-lean-435 (root package dep); not present |
| leanc | PASS | [284s]  LeanC regenerates identically; CLean (C_lean_all) builds |
| nk_lean | SKIP | nk_lean: DEPFREE's checker, not in this tree |

`MAIN CHECKS: no FAIL (see SKIP lines for the parts slot 6 / S5 must run)`

SKIPs: `rv`, `root`, `mathlib` need the Sail RISC-V model (`../deps`), absent here; `arm`, `x86` are opt-in
(S5 / Kraken); `nk_lean` is not in this tree. The root package (`lake build` at the top, `review_axioms.sh`) was NOT built.
`ParInv*` is in the root build too (lib `NanoSelf`), from the same sources as `Main/`'s `NanoSrc`.
