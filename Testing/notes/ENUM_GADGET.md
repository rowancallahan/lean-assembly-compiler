# ENUM_GADGET: one gadget for proof by enumeration

Written on branch `keep_round1_enumgadget` (from `keep_round1_final-green` @ 0d0a1533, 2026-12-05) as a prototype; the
module has since been merged: `Nano/Base/Enum.lean` is in this tree.
Module: `Nano/Base/Enum.lean` (core Lean only: `import Lean`; no Mathlib/Batteries, no new axiom, no `native_decide`).
Builds on ABSTRACT_SURVEY.md (V1/V2), PROOF_AUDIT.md (R1, W1/W2, P5), LIB_SURVEY.md (core/Std only) (these three are on their own branches, not on green: Testing/notes/ARCHIVE.md "Branch-only work"), CONSOLIDATION.md §4.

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

Six files in four areas. Lines = `wc -l` of the file on green → on this branch. Times = lake's per-module time; "before"
is the cold baseline build of green (root 44 m 12 s wall, Main `Joint JointLean` 31 m 34 s, the two ran in parallel for a
while, 4 cores), "after" the incremental rebuild with the change (root 8 m 01 s, 86 modules rebuilt; Main 5 m 42 s), so
single-module numbers carry ±20–30% load noise.

| demo | area | family (case type) | gadget part | lines | module time before → after |
|---|---|---|---|--:|---|
| `Nano/Parser/ParRunWFStep.lean` | parser | `gh_<frame>`, 46 (Frame) | `gh_all` (one `cases`, 5 hand cases) + `enum_family gh from gh_all` | 245 → 94 (−151) | 14 s → 9.7 s (Main: 30 → 11 s) |
| `Nano/Parser/ParRunWFInv.lean` | parser | `si_<frame>`, 46 (Frame) | `si_all` + `enum_family`; the `prim`/`argAtom` hypothesis is a `match`-typed auto-param (`:= by exact trivial`), so call sites are unchanged | 226 → 78 (−148) | 8.9 s → 9.0 s (Main: 16 → 11 s) |
| `Nano/Parser/ParRunWFPres.lean` | parser | user of both (46-arm dispatcher) | **unchanged file**, rebuilt against the generated names | 0 | 6.2 s → 3.2 s |
| `Nano/Run/JArmStepB.lean` | J → AArch64 (codegen/opcode) | `stepAt_{8,9,10}` (`cj .geu/.ltu/.eq`), `stepAt_{13,14}` (`beqz/bnez`) | two `enum_lemmas` templates (6 and 7 placeholders: constructor, inversion lemma, condition, encoding constants) | 828 → 712 (−116) | 56 s → 39 s |
| `Nano/Base/Riscv/Steps/Regs.lean` | RISC-V (Sail) | `xval_insert_x1..x31` (Register) + 4 proofs with 32-arm `match j` tables | `enum_lemmas R K over [(x1, 1), …]`; `enum_cases j`/`enum_cases rd` for the tables | 336 → 119 (−217) | 106 s → 120 s, 131 s (two rebuilds) |
| `Nano/Base/Riscv/Steps/Step.lean` | RISC-V (Sail) | `Cfg.x1..x31` (Register) | `enum_lemmas` | 400 → 341 (−59) | 22 s → 23 s |
| `bridge/Bridge/GenBits.lean` | bridge (con-leche `Denotes`) | `bin_and/or/shl/shr/xor/div/mod` (UInt64 operator) | one `enum_lemmas` template, 11 placeholders (operator, Lean head, instances, conversion facts, `toNat` law and its proof as a term) | 809 → 547 (−262) | 88 s → 99 s (Main) |
| `Nano/Base/Enum.lean` | — | the gadget | | +131 | 1.4 s |

Net: −953 proof lines in the six files, +131 for the gadget, +1 line in `bridge/lakefile.toml` (`Nano.Base.Enum` added to
`NanoExpr`'s globs, which lists its modules explicitly). Time: no consistent change; JArmStepB and the parser files got
faster, GenBits (+11 s) slower within noise; Regs is consistently slower (+14 s, +25 s in two rebuilds), see next sentence. `enum_cases` on `Fin 32` costs one
`decide` of a closed 32-way disjunction (~0.15 s per use); `simp [*]` over the 31 `r ≠ .xk` hypotheses in
`xval_insert_other`/`xset_get_other` is the likely cause of Regs' extra time (the old proof passed one hypothesis per arm).

Names. Every theorem name the six files had on green still exists with its statement (checked by `#check @…` of all 264
old names after the build: 196 root, 68 bridge). The generated ones: `gh_*`/`si_*` (41 each, from `enum_family`),
`stepAt_8/9/10/13/14`, `xval_insert_x1..31`, `Cfg.x1..31`, `bin_*` (from `enum_lemmas`). `enum_family`'s corollaries have
the constructor fields as implicit binders, as the hand lemmas had; `si_prim`/`si_argAtom`'s last hypothesis is now
stated through the `match` (definitionally the old one). A first version put `enum_family`'s names in the root namespace
(the callers still resolved, which hid it); the name check caught it, fixed.

Gates (this branch, after the change and after the namespace fix; root 8 m 26 s, Main 5 m 13 s incremental): root `lake build` OK; `Main/` `lake build Joint JointLean` OK; `review_axioms.sh`
OK (8 theorems, axioms as pinned); `spec_check.sh` OK (Spec/ = FROZEN.sha256, 16 files); `git diff 0d0a153 -- Spec Main` empty (headline
statements untouched). No `sorry`/`admit`/`native_decide`/`axiom` added. Not run: `main_checks ROOT=1` (time), the ARM
build (`JointCloseDM`; none of the changed files is in its closure except through `Nano.Base`… not checked), bridge's
own `lake build BridgeReal` (GenBits is in the Joint closure, which built).

## 4. Estimate for all covered families

Measured rate on the demos: a ≥ 0.9-uniform family loses 60–90% of its lines (gh/si 62%, Regs 65%, GenBits 32% of the
file = ~85% of the family); a ~0.75 family only the sub-groups that share ≥ 70% of their lines (JArmStepB: 5 of 12
lemmas, 22% of the family).

| family (file) | uniformity | lines now | estimated saving |
|---|--:|--:|--:|
| done here (6 files) | | 2,844 file lines | −953 (measured) |
| GenBuf `case_*` (bridge) | 0.98 | 164 | −120 |
| NanoLDen `hty_*`, `cong_*`, GenOps/GenIte `conv_*` (bridge) | 0.7–0.8 | 376 | −120 |
| Arm/apc `dec_*`, `dm_*` (Reg, Mem, Imm, Branch, A64DMN), Mach `ev_*`/`dec_*`/`law_*`, KMem/KBr `blk_*` (DeepMind) | 0.7–0.99 | ~1,000 | −400 (needs the ARM build to verify) |
| JArmStepA `stepAt_*`, `e40_*`, JArmCand `acc*` | 0.71–0.91 | 409 | −150 |
| SimW `sim_*`, ArmRA `t0_*`, ArmRA2 `c0_*`, ArmNat `n_*`, CjUnique `V_*`, ExprBridge `encG_*`, Run/Bridge `g*_enc` | 0.68–0.84 | 1,423 | −450 |
| NumP11 `u42_*`, NumP6 `M40_*`, OwnP6 `o22_*`/`rf_*`, NumP12 `m_col_*`, NumP20 (the ≥ 0.8 numbered groups) | 0.74–0.87 | 450 | −180 |
| in-proof literal tables (NatEnc, NdWidthB, ParSerLen, EVSRun, DsSound, …) via `enum_cases` | | ~250 | −80 |
| 61 `rcases (by omega : j = 0 ∨ …)` splits via `enum_cases j from a to b` | | ~90 | −40 (readability, not time) |
| **total if applied to every covered family** | | | **≈ −2.5k (−0.95k measured + ≈ −1.5k estimated)** |

That is ~2% of the 115k proof lines: enumeration is a small slice of the repetition. The large repeated blocks (node-kind
families 9.3k, numbered machine functions 5.1k, lexer 3.3k) are not enumerations of one proof and need the parametric
abstractions of ABSTRACT_SURVEY §4 (A, B, C, D, E). The gadget's other value is maintenance: adding a register, operator
or frame is one row or nothing, not a copied proof.
