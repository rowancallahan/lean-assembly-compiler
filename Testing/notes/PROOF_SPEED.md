# PROOF_SPEED — proof build time, 2026-12-10

Base: `keep_round1_final-green @ afd07e0a`. Branch: `keep_round1_proofspeed`.
Machine: 4 cores, Lean 4.35.0-rc3. Target profiled: `cd Main && lake build Joint JointLean`, cold
(970 modules, con-leche included).

Scope: local changes to HOW four proofs are elaborated. No statement, table entry, literal text, generated file
or binary changed. No new axioms / `sorry` / `native_decide` / requires.

## 1. Profile of the base

Cold build is CPU-bound, not critical-path-bound: wall 744–888 s, sum of module times 2380–2820 s (depends on
machine load), critical path 244–287 s. Cutting total CPU matters; trimming imports would not (not pursued).

Critical path (base): Lex2Sound → Main.Sem → Expr.Correct → … → GenCases → **GenBits** → GenBuf → Gen.Frag →
**Close.NTr** → PreM → Close.Prefix → Avoid → …

15 slowest modules (base, first cold run, s):

| s | module | area |
|---|---|---|
| 53 | Bridge.GenBits | mine — fixed |
| 45 | Bridge.Gen.InferN.Lit | mine — fixed |
| 36 | Nano.Lexer.Lex2Sound | LEX sessions |
| 36 | ConLeche.Verify.Cached.DiscC5 | dependency |
| 30 | ConLeche.Verify.PairM | dependency |
| 29 | Nano.Codegen.GenRef | CMP-TABLE |
| 28 | Nano.Lexer.DsSound | LEX sessions |
| 24 | ConLeche.Frontend.Scan.Equiv | dependency |
| 24 | Bridge.Close.NTr | mine — fixed |
| 23 | Nano.Parser.ParSpecTail | mine — partly |
| 23 | Nano.Parser.ParRunSmall | not mine |
| 23 | ConLeche.Model.InstallRun | dependency |
| 22 | ConLeche.Model.Inductives.GenRecRules | dependency |
| 22 | ConLeche.Kernel.NatOpPins | dependency |
| 22 | ConLeche.Frontend.Scan.Equiv.Objects | dependency |

Then: MainConvX 21, ConLeche BridgeDecl 21, Close.LoopNoCEmit 21, Close.Prefix 17, OwnPLoops 16, ParRunWFFr 15,
ParInvDefs 15, GenIte 13, NumPLw 12, NumPDef 10, IteThmsOk 10, InferN.Ite 10, Gen.Calls 10, GenBuf 9, ItTab 9.

Slowest declarations found (`-Dtrace.profiler=true`):

| where | cost | cause |
|---|---|---|
| GenBits, every `tyb` use | ~14 × 2.2–3.4 s | `tyB rfl`: elaborator evaluates `infer` on the whole term by `rfl`, once per use |
| InferN.Lit `case_bin` | 41 s | `chk_consB … rfl`: Bool `==` on open `Expr` terms through `instDecidableEqExpr`, ~1.8 s × 2 per branch |
| Close.NTr `ntr2` | ~25 s | default `decreasing_tactic`, ~1 s per recursive call × 25 |
| ParSpecTail `nobot` | 12 s | three `simp_all [-Prod.forall]` of ~4 s each, sequential in one proof |
| ParSpecTail `tl_down` | 5 s | same style |
| LoopNoCEmit `emitConsts_reserved`, `emitConsts_noPrefix` | ~10 s kernel | `decide +kernel` over name tables |
| GenIte `case_cases` / `case_ite` | 7.8 / 6.6 s | large single proofs |
| NumPLw `u82_snd` | 4 s | `repeat' split` |

## 2. What changed

| file | change | module time (s), base → new (cold A/B, 2 runs each) |
|---|---|---|
| `bridge/Bridge/GenBits.lean` | `tyb` no longer runs `infer` by `rfl`. Added per-head typing lemmas (`tyNat`, `tyBinN`, `tyAdd`, `tyMul`, `tyMod`, `tyDivN`, `tyLand`…`tyShr`, `tySuc`, `tyOfN`, `tyInst*`) and a recursive `tyb_tac` that composes them; falls back to the old `tyB rfl`. Tables and statements untouched. | 60, 60 → 11, 10 |
| `bridge/Bridge/Gen/InferN.lean` | new `chk_consE`: same as `chk_consB` but takes the argument type as an `Eq`, so no Bool `==` is evaluated. | 1.3 → 1.4 |
| `bridge/Bridge/Gen/InferN/Lit.lean` | `case_bin`: 5 of 6 `chk_consB … rfl` → `chk_consE … rfl` (the 3rd uses the `eqs.contains` branch and stays). | 52, 52 → 18, 16 |
| `bridge/Bridge/Close/NTr.lean` | `ntr2`: explicit `termination_by` / `decreasing_by` (`simp only [sizeOf specs]; omega`). | 32, 31 → 12, 15 |
| `Nano/Parser/ParSpecTail.lean` | successor step of `nobot` split into `nobot_E`, `nobot_P`, `nobot_A` (same tactic bodies) so they elaborate in parallel. `nobot` statement unchanged. Wall only; CPU is not reduced. | 27, 26 → 19, 20 |

Tried and reverted (no gain): `chk_consE` in InferN/Ite and IteThmsOk; replacing `simp_all` by targeted `simp … at`
in ParSpecTail (goals stop closing — these are search proofs).

Line delta vs afd07e0a (before this note): 5 files, +174 / −64.

## 3. Cold A/B

Alternating runs, fresh worktrees, all build dirs wiped (con-leche too), nothing else running.
The machine was ~15 % slower during the A/B than during the first profile (base then: 744 s), so compare within
this table only.

`cd Main && lake build Joint JointLean`:

| run | base wall (s) | new wall (s) | base Σ modules | new Σ modules |
|---|---|---|---|---|
| 1 | 843 | 792 | 2687 | 2643 |
| 2 | 888 | 819 | 2818 | 2757 |
| mean | 866 | 805 | 2753 | 2700 |

Wall: −60 s (−7 %). Critical path (run 1): 287 → 219 s (−24 %).
The four changed modules: 171 → 58 s of module time (−113 s, −66 %). The Σ-modules column moves less than that
because per-module times are wall times under 4-way contention and run-to-run noise is ±5 %.

`cd bridge && lake build BridgeReal` (1 run each): 747 → 669 s wall (−78 s, −10 %); Σ modules 2267 → 2136.

Honest size of the win: ~7–10 % of a cold build. Most of the remaining time is outside the edited area
(con-leche ≈ 35 % of module time, Lexer, Parser run proofs, SelfHost).

## 4. Remaining slow spots, with ideas

| module (new, s) | what | idea |
|---|---|---|
| InferN.Lit (16) | `case_bin`: ~10 × 0.8 s `.of (k := 10) rfl` | closed lookup lemmas `fragTab [] n = some h` by `decide +kernel` + `fragTab_mono`, build with `inf_apps` |
| Close.LoopNoCEmit (27) | kernel ~10 s in `emitConsts_reserved` / `emitConsts_noPrefix`, tactic ~10 s | prove per-name facts once, fold with a list lemma instead of one big `decide` |
| Close.Prefix (21) | typeclass ~5 s spread over thousands of < 3 ms calls (`nokTs_cnsts`, `nok_ag`, `N_cnsts`, `auxRecs_keys`) | not localized; would need `simp only` lists throughout |
| GenIte (14), GenBuf (10), ItTab (9) | `decide +kernel` table lookups keyed by string names | inherent while names are strings |
| GenIte `case_cases` / `case_ite` | 7.8 / 6.6 s single proofs | split per branch, as done for `nobot` |
| ParSpecTail (20) | `simp_all [-Prod.forall]` ×3 at ~4 s; `tl_down` 5 s | `tl_down` can be split the same way; real fix is `simp only` with a recorded lemma list (`simp?`), brittle |
| NumPLw (12), NumPDef (10) | many ~1 s proofs; `repeat' split` 4 s in `u82_snd` | explicit `split` sequence |
| out of area | Lex2Sound 41, DsSound 32, GenRef 28, MainConvX 25, ParRunSmall 25, con-leche DiscC5 41 / PairM 32 | other sessions / dependency |

Extensibility note: `tyb_tac` is now a table of head lemmas — a new Nat operator in the PreOk tables needs one
`tyBinN` instance and one `first` alternative; forgetting it is not an error, only slow (falls back to `tyB rfl`).

## 5. Gate

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` at 4366865: exit 0, wall 4113 s.

| check | result |
|---|---|
| generated | PASS — 221 inputs/outputs as recorded |
| joint | PASS — 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker | PASS — `--fresh` Joint, JointLean: exit 0 |
| nocap | PASS |
| bridge | PASS — `lake build BridgeReal` |
| close_e2e | PASS — 16/16 fragments, PreOk true |
| arm | SKIP — needs ARM=1 (S5) |
| x86 | PASS — 27939 instructions, 0 mismatches |
| root | PASS — 8 theorems, axioms as pinned |
| selfhost | PASS |
| fuzz_lean | PASS — 25 probes, 0 FAIL, 3 narrow |
| fuzz_qemu | PASS |
| fuzz_j | PASS — 344 pairs |
| mathlib | PASS — 728 cases |
| leanc | PASS — LeanC regenerates identically |
| nk_lean | SKIP — not in this tree |

ARM-closure files touched (not rebuilt here, arm was SKIP):
`Nano/Parser/ParSpecTail.lean` (Arm/apc glob `Nano.Parser.+`); `bridge/Bridge/GenBits.lean`,
`bridge/Bridge/Gen/InferN.lean`, `bridge/Bridge/Gen/InferN/Lit.lean`, `bridge/Bridge/Close/NTr.lean`
(Main/lakefile-arm.toml `Bridge.+`).
