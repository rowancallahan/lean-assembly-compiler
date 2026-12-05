# ENUM_GADGET: one gadget for proof by enumeration

Branch `keep_round1_enumgadget` (prototype, not for merge), from `keep_round1_final-green` @ 0d0a1533, 2026-12-05.
Module: `Nano/Base/Enum.lean` (core Lean only: `import Lean`; no Mathlib/Batteries, no new axiom, no `native_decide`).
Builds on ABSTRACT_SURVEY.md (V1/V2), PROOF_AUDIT.md (R1, W1/W2, P5), LIB_SURVEY.md (core/Std only), CONSOLIDATION.md §4.

## 1. Census: proof-by-enumeration families on green

Method (script in the session scratchpad, not committed): every `theorem`/`lemma` outside generated files
(`Testing/scripts/generated.py --list`), `Testing/` and `Arm/model`; a family = ≥ 4 declarations in one file whose names
share a stem and differ in one `_`-separated part or a trailing number (`gh_expr`/`gh_prim`, `stepAt_8`, `x17`); each
declaration counted once (largest family). **uniformity** = mean `difflib` ratio of the proof texts (identifiers and
numerals masked) to the family's medoid: ≥ 0.9 is one proof copied, ~0.7 is one skeleton with different constants,
≤ 0.5 is different proofs that only share a naming scheme. Lines = declaration lines (statement + proof).

Totals: 388 name families, 2,867 declarations, 39.6k lines. Of these 257 families / 15.7k lines have uniformity ≥ 0.6.
Classified by what the family is indexed by:

| case type | families | lemmas | lines | uniformity | biggest members (file: family, lemmas, lines) | gadget part |
|---|--:|--:|--:|--:|---|---|
| parser `Frame` (46 constructors), uniform proof | 2 | 92 | 301 | 0.93 | ParRunWFStep `gh_*` 46/155, ParRunWFInv `si_*` 46/146 | `enum_family` |
| RISC-V register x1..x31 | 2 | 63 | 163 | 0.98 | Regs `xval_insert_x*` 32/99, Step `Cfg.x*` 31/64 (+ 5 in-proof 32-arm `match` tables, 160 lines) | `enum_lemmas`, `enum_cases` |
| J instruction (JArm step, JArmCand) | 5 | 37 | 1,002 | 0.75 | JArmStepB `stepAt_*` 12/539, JArmStepA `stepAt_*` 8/327, JArmCand `acc*` 5/42 | `enum_lemmas` (per skeleton group) |
| J / RISC-V opcode (Run: SimW, ArmRA*, ArmNat, CjUnique, ExprBridge, ArmTarget, SafeRun) | 20 | 256 | 3,795 | 0.59 | SimW `sim_*` 15/375, ArmNat `n_*` 22/306, ArmRA `t0_*` 13/278, ArmRA2 `c0_*` 11/220, ExprBridge `encG_*` 13/102 | `enum_lemmas` on the ≥ 0.7 sub-groups |
| AArch64 instruction (Arm/apc, DeepMind) | 30 | 218 | 2,040 | 0.69 / 0.82 | Reg `dec_*` 10/60 (0.99), Reg `dm_*` 10/89 (0.93), Mach `ev_*`/`dec_*` 20+20, A64DM `F_*` 14/321, KMem `blk_*` 4/184 | `enum_lemmas` |
| UInt64 operator / prelude prim (bridge) | 8 | 83 | 1,130 | 0.81 | GenBits `bin_*` 7/315 (0.99), GenBuf `case_*` 5/164 (0.98), NanoLDen `hty_*` 28/128, `cong_*` 13/68 | `enum_lemmas` |
| node kind (Sk / Ev / emit cases, 10–14) | 66 | 554 | 9,288 | 0.55 | GenRef `v_*` 11/889, `t_*` 5/629, Correct `*_ok` 20/621, MainBridge12 `tail_*`, bridge Gen `*_case` (×4 files) | **not covered** |
| numbered machine function (`u42`, `o17`, …) | 40 | 214 | 5,084 | 0.58 | NumP4 `*_ok` 13/753, NumP27 11/730, OwnP4 4/272, OwnP12 `fin_*` 5/208 | **not covered** (a few ≥ 0.8 groups: `enum_lemmas`) |
| lexer state / char class | 13 | 104 | 3,305 | 0.39 | DsSound `t*_sound` 13/1,061, Lex2Sound `s*_sound` 13/1,008 | **not covered** |
| parser `Frame`, per-handler (ParInv*/ParRunExpr*) | 12 | 77 | 1,865 | 0.59 | ParRunExprMain `expr_*` 5/536, ParInvHdr `h_*` 4/465 | **not covered** |
| parser mutual function (8: pE … pU), fuel induction | 5 | 40 | 1,108 | 0.63 | MainTyP/DBPar/SelfOKP/ParSerLen/OwnWF `*_step` | **not covered** (needs an induction principle, survey D) |
| same prefix, unrelated statements | 185 | 1,129 | 10,511 | 0.57 | (`*_len`, `*_ren`, `*_mono`, …) | not enumeration |

Enumerations inside one proof (not separate lemmas): 77 runs of ≥ 6 `| pat =>` arms in proof/def text, 913 arms
(45 literal tables with one repeated arm, 569 arms; 32 `exact name_C …` dispatchers, 344 arms; the biggest is
ParRunWFPres's 46-arm frame dispatcher). Plus 61 `rcases (by omega : j = 0 ∨ j = 1 ∨ …) with rfl | rfl | …` case
splits on a bounded `Nat` (SafeRun 17, RoomRun, HostOn, ExprExact, RvEnc, ArmRA2, …).

Already collapsed before this branch (CONSOLIDATION §4): W1 `ks_all` (46), W2 `cx_all`/`bs_all` (34 + 40), R1
`xval_insert_tac` (31 proofs → one tactic, but 31 statements kept).

## 2. The gadget

Three entry points in `Nano/Base/Enum.lean` (~120 lines), sharing one idea: the case list is written once, the
per-case work is generated.

```
enum_cases x                      -- tactic, x : Fin n (n literal): n goals with x := 0 … n-1 (decide)
enum_cases x from a to b          -- tactic, x : Nat: goals x := a … b (omega on the context's bounds)
enum_lemmas P₁ … Pₖ over [(c₁₁, …, c₁ₖ), …] in
theorem foo_P₁ … := …             -- command: one declaration per row; ident Pᵢ ↦ row term,
                                  --   name part `Pᵢ` ↦ row text (foo_R ↦ foo_x1, Cfg.R ↦ Cfg.x1)
enum_family pre from thm          -- command: thm : ∀ (c : I) …, P c …; adds pre_C {fields} … : P (I.C fields) …
                                  --   := thm (I.C fields) for every constructor C without a pre_C yet
```

Choice among the three candidates of the brief:
* *`FinEnum`-style class + `decide`/`simp` over a case list* covers only statements that are closed and decidable
  (tables of numbers); almost no family here is (their statements quantify over machine states). It survives as
  `enum_cases`, which uses `decide` only for the closed fact `∀ y : Fin n, y = 0 ∨ … ∨ y = n-1`.
* *Generic "∀ c ∈ table, P c" lemma proved by evaluation* needs `P c` to typecheck uniformly. It fails on the register
  family: `RegisterType` is a type family, so `m.insert (xr k) v` has no type for a variable `k` (R1's finding,
  CONSOLIDATION §4). It works for constructor families, and that is `enum_family` (the `∀` lemma is one `cases`; the
  per-constructor names other files cite come back as one-term corollaries, so callers do not change).
* *A macro generating per-case lemmas from one template* (`enum_lemmas`) is the one that covers the most: it is
  syntactic, so each instance is elaborated with its own constants (registers, opcodes, magic encodings, constructor
  names, the private inversion lemma of that case). It covers the register, J-instruction, opcode, AArch64 and
  UInt64-operator families, i.e. every covered row of §1 except the Frame row.

What it cannot cover, and why:
* **Node-kind families** (GenRef, Correct, MainBridge/Conv/ConvX/ConvF/Shift, bridge `*_case`): the per-case proofs
  are different arguments (uniformity 0.55), not one skeleton with different constants. They need a parametric
  lemma (survey A: outcome-parametric E bridge; B: mode-parametric node lemma; E: emit induction principle).
* **Numbered machine functions** (NumP*, OwnP*, ParInv handlers): each lemma is about a different numbered function
  of the compiler; the statement is not a function of a case value. Needs code-shape lemmas (survey C).
* **Parser fuel induction** (`*_step` over pE … pU): an induction principle, not an enumeration (survey D).
* **Lexer states** (Lex2Sound/DsSound): different code per state (uniformity 0.39).
* **Dispatchers whose arms pass different arguments** (ParRunWFPres, 46 arms): `cases` already is the enumeration.
* A template only pays when the members share ≥ ~70% of their lines; a family at 0.6 typically splits into 2–3
  skeleton groups plus singletons (JArmStepB: {8, 9, 10}, {13, 14}; 6/7 differ in operand order and stay).

## 3. Demos

MEASUREMENTS_PLACEHOLDER

## 4. Estimate for all covered families

ESTIMATE_PLACEHOLDER
