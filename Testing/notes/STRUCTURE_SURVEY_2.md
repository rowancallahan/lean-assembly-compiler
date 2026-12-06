# STRUCTURE_SURVEY_2: making a new language feature touch fewer places

Read-only survey of `keep_round1_final-green @ ab8cad7b` (2026-12-06). No `.lean` file changed. Nothing was built: every
number is a `wc` / `grep` / `git show --numstat` count (exact, with the caveat noted per row) or is labelled **estimate**.
Area: Nano/{Parser, Lexer, Ownership, Codegen, Expr}, bridge/. Extends ABSTRACT_SURVEY (A–H), PROOF_AUDIT, ENUM_GADGET,
FEATURE_BLOCKERS, FRONTNARROW §3–4; does not repeat them.

## 0. Top findings

| # | finding | evidence (short) |
|--:|---|---|
| 1 | FRONTNARROW §4 stopped comparisons because it assumed the **swap** design (`a > b` := `b < a`). A swap needs operand token boundaries, so it cannot be a token-level desugar (like `Dsg`'s match), and it breaks slot order. The alternative, **a new `cmp` code per operator, never reordering**, keeps source order. | `ParSpec.pExpr` threads `nx` through a, b, t, e in order; `Nd.ite` already carries `cmp : Nat`; `SemCore.ev`: `if c = 1 then x = y else x < y`; 107 `.ite _` matches already treat `cmp` as opaque |
| 2 | `cmp` is a bare number with its range hard-coded in ~35 places in 19 files; `bin op` has an `opInfo` table and a generic bound. Making `cmp` data (one table module) is the prerequisite for any comparison operator. | §3 P1 |
| 3 | Token codes are anonymous numerals and were already reused once (22/24/25: `≠ && ||` → `^^^ / %`). The lexer side of an operator is cheap (`^^^ / %`: 10 hand-written files, 106 changed lines); the cost is wherever a new meaning must be proved. | §1 row ops-tokens |
| 4 | Every `Nd` constructor is pattern-matched in 50–59 files (125–210 lines) outside generated code; `Na` (ExprSpec) copies `Nd`'s 10 constructors plus 2 flags; `children` is written out 3 times. A new node kind is a ~55-file change, not a 14-case change. | §2 |
| 5 | The ABSTRACT_SURVEY item C idea ("one refinement framework for ParInv / NumP / OwnP") is **weaker than stated**: the three families do not share a step spine (measured below). What they share is the UInt64/bounds arithmetic (~3.4k `omega` calls) and the invariant style. | §4 P6 |

## 1. What past features cost (hand-written = not `Cert/`, `SrcLink/Data*`, `Top`, `LeanC`, binaries, tests)

Counts from `git show --numstat`. "Lemmas" = names listed in the commit or note (not counted by tool).

| feature | commit | hand-written Lean files | changed lines (hand-written) | lemmas named | generated churn (not reviewed, mechanical) | other |
|---|---|--:|--:|---|---|---|
| hex numerals | 5020e45e | 6: Lex2Spec 15, Lex2 33, Lex2Sound 209, MainTokWF 5, Sem 6, CData 6 (+ Cert/All 6) | ~280 | 7 new (`s33_eq s34_sound s35_eq hexLit_allD op_not48 hex_step hex_ok`) + 1 new case in `s9_sound` | 143 of 208 files (SrcLink Chk/Data 109, Cert/Defs, LeanC); +7.3k/−6.8k lines | probes, fuzz, 3 `.bin` |
| CR LF | 7e371ee0 | 7: Lex2Spec 11, Lex2 5, Lex2Sound 53, Lay 2, LaySpec 2, LaySound 5, LaySound1 6 (+ LeanC 8) | ~150 | 4 touched (`s4'_eq`, `kind_spec`, scope-line `hv`, `l4_eq/pre_bnd/l9_eq`) | 12 files, +~110/−~40 | probes |
| layout check (new pass) | 75d1ca4a + 7c90ffaa | 6 new (1,945 lines) + gating edits in Sem, NativeNano, ExprSpec, ChkEmit, 2 bridge files (4 lines each), 3 drivers | 1,945 new + ~60 | `l10_eq`, `l10_sound` (+ helpers in LaySound1–3) | 145 files, +7.7k/−6.8k | 4 spec rules |
| `^^^ / %` tokens | 0cd0afc3..801bcd8b | 10: ParInvLook 35, Lex2Sound 21, ParInvBuild 12, GenArm 10, Lex2 9, ParSpec 7, Par1 4, Lex2Spec 4, MainTyP 2, ParRun 2 | 106 | `op_corr` (ops 8–10), `opInfo_rng`, `kw_look` | 24 files, Top.lean 308 lines | ops 8–10 already existed in Gen / ARM (bed4bd5a), so this is front-end only |

Reading:
* A lexer-level widening costs 6–10 files and 100–300 hand lines, **plus every self-hosting generated file is re-emitted**
  (the C source text changed). Hand-written cost is small; the generated churn is why each feature needs a full
  `generated.py` / Chk rebuild (build-time, not proof effort).
* The only feature that was a real proof (layout) is a **new pass beside the pipeline** (read-only check, 1.9k lines), not a
  change inside Parser/Gen. Passes that observe the token or byte stream and do not feed Gen cost one file family; a change
  to what the AST means costs §2.
* `^^^ / %` was cheap because the AST node (`bin op`) already took a table-looked-up code and ops 8–10 existed downstream.
  `ite cmp` has no equivalent table (P1).

## 2. Touch set of a new AST node kind (measured on `Nd`)

Files (outside `SrcLink/Data`, `Cert/Defs`, `Tests/`) that mention `Nd` and a given constructor, in Nano + bridge + Main:

| ctor | files | lines | | ctor | files | lines |
|---|--:|--:|---|---|--:|--:|
| const | 50 | 167 | | pair | 55 | 158 |
| loc | 54 | 123 | | call | 52 | 125 |
| bin | 57 | 161 | | prim | 51 | 136 |
| ite | 59 | 175 | | loop | 50 | 135 |
| letE | 56 | 190 | | cont | 50 | 211 |

(Regex-based; overcounts files that mention `Nd` and the ctor name for another reason, undercounts qualified-only uses.
Treat as ±15%.) Structural recursions over `Nd`: ≥ 25 `def … : Nd → …` (NdSem 8, NdWidth 4, NdRun 2, OwnSpec/OwnP* 5,
SemCore 3, NumSpec 2). The children list `[.call _ as => as | .prim _ as => as | .loop z s => [z, s] | .cont e => [e]]`
is written out at NumSpec:80, NumSpec:183, NumP0:55. `ExprSpec.Na` (line 120) re-declares all 10 constructors plus
`letE pr` / `nil lst`, with `Na.erase : Na → Nd` (13 lines) as the bridge. Gen's own relation `CG/CT` (GenRef:269–350)
has one constructor per kind per mode **plus** `sIte` (signed IF, recognised by a 16-word pattern `SPat`): that special
case costs 31 mentions in 6 files (GenRef, NdCG, NdCGv, NdCGt, …), i.e. a pattern-match special case at the IR level is
cheap to add (6 files) but is paid for twice (value and tail mode).

## 3. Patterns

Columns: saving = **estimate** unless stated; effort in agent-days; "headline/Spec" = does it change a statement? `Spec/`
itself (frozen) is never touched by any item. Reference definitions the statements use (`Lex2Spec`, `ParSpec`, `SemCore.Sem`,
`ExprSpec.emitXs`) are **not** in `Spec/` but are statement words: flagged "owner" where an item must change them.

| id | pattern | evidence | proposed abstraction | saving | effort | risk | headline / Spec |
|---|---|---|---|---|--:|---|---|
| **P1** | **`cmp` as data, no swap.** `ite cmp` uses literals 1 (`==`) and 2 (`<`) | `ParSpec` pExpr: `c = 23 ∨ c = 20`, `if c = 23 then 1 else 2`; Par1 `v108`: `if t == 23 then k1 else if t == 20 then 2`; `SemCore.ev:79` `if c = 1 … else <`; range check `cmp = 1 ∨ cmp = 2` / `- 1 < 2` hard-coded 35× in 19 files (GenRef 13, NdCG 2, GenWidth 2, OwnP* 5, ExprSpec, Correct, Gen, GenArm, bridge XshOk/Ann, SelfHost/Bridge 2, NumP7, NatSim, HostOn); 107 `.ite _` matches are already cmp-opaque | One module `Cmp`: `cmpOK : Nat → Bool`, `cmpEval : Nat → UInt64 → UInt64 → Bool`, `cmpTok : Nat → Option Nat` (token → code), `cmpJump : Nat → (opcode, swapRegs, flip)` for Gen. Replace the 35 literals by `cmpOK`; Sem uses `cmpEval`. A new operator = a new row, parse order untouched (operands and branches are never exchanged; `>` swaps the two **registers** at emission, `!=` flips branch polarity). `&&`/`||`: see P2 | refactor: 35 sites; per operator afterwards ~lexer 7 lines (as `^^^`: Lex2Sound +21 for 3 ops) + table row + Gen/ARM template + `Cmp` lemmas. Total for `> >= <= !=` **estimate** 6–10 d instead of "multi-day, stopped" | 3–4 d refactor, then 1–2 d per operator group (estimate) | medium: GenRef `ite` + `sIte` constructors and the Run templates (`ifHd`, NdCG 4 uses) change; `NumSpec.cmpG` must type `>`/`!=` like `<` (shared function, 1 site) | owner: `SemCore.ev` ite clause and `Lex2Spec.opTable`/`ParSpec` change (conservative extension: old programs keep their meaning) |
| **P2** | **Conditions as a tree** for `&&`, `||` (and `!`) | `if a && b then t else e` as nested `ite` duplicates `e` (parsed twice → two sets of slots, `nx` threading); Gen already carries exit-patch lists (`CG … E`, the last index) and `JOk` range checks per jump | A `cond` position in `ite` (`cmp a b` leaf, `and`, `or`) compiled by jump lists to the then/else heads; one node kind, then/else appear once. Needs P1 first | unmeasured; avoids duplicating branch proofs | 8–12 d (estimate) | high: new AST kind → §2 touch set (≈55 files); do only after P4 | owner: Sem, ParSpec |
| **P3** | **Token tags as names.** 46-entry `Frame` and ~40 tag numbers are numerals | tags 22/24/25 reused (ParSpec header); tag tests `t == 23` in Par1 (C code, must stay numbers), `okTag` list in ParSpec; `opTable`/`kwTable` appear in Lex2Spec, Lex2Sound, MainTokWF, Sem, SrcLink; `okTag` in 6 files; `opInfo` in 7 | Spec side only: `abbrev TagEq := 23` style `def`s in Lex2Spec (`tag_eqeq`, `tag_lt`, …), proofs `simp [tag_eqeq]` / `decide`; C code unchanged (still numbers) | readability + no accidental reuse; lines ≈ 0 | 1–2 d | low | none (definitional unfolding; C text unchanged so no regeneration) |
| **P4** | **Parametric AST + one `children`/fold.** `Nd`, `Na`, and 25 `Nd →` recursions | §2 numbers | `Nd` generic in annotation (`Nd α` with `α := Unit` for `Nd`, `{pr, lst}` for `Na`) so `erase = map (fun _ => ())`; one `Nd.children` + `Nd.fold` lemma set (size, any, all, induction principle) used by NumSpec (3 copies), SemCore (`callsLt`, `selfOkS`), OwnWF (`NdAr`), NdRun/NdWidth | removes 3 children copies + `Na.erase`/`eraseL` (13 lines) + ~15 duplicated node-case lists; the 55-file touch set shrinks only for files that do structural recursion generically (**estimate** −10 to −15 files) | 5–8 d | medium: `Nd` is the type in `Sem` (statement); changing its definition to a parametric one is an owner-level change even if `Nd Unit = Nd` is by `rfl` | owner: `ParSpec.Nd`, `SemCore` |
| **P5** | **Frame descriptors** (ParRun's 46 frames) | 46 `Frame` ctors; `ifCmp/ifThen/ifElse/mkIte` appear in 11 parser files (47 mentions); `keepsCtx/keepsBs/final` already exist as per-frame booleans (ParRunWFFr/WF) and `cx_all/bs_all/gh_all/si_all` already collapse per-frame lemmas (W2, V1/V2) | Go one step further: a `Frame.info : Frame → {final, keepsCtx, keepsBs, effect}` record; every new frame fills one row; ParInv handlers (48 files) stay hand-written (bespoke memory facts) | extends ABSTRACT_SURVEY H; small (new frame = 1 row + 1 handler, instead of + N dispatch arms) | 2–3 d | low | none |
| **P6** | **Shared L1/L2/L3 framework: weaker than item C claimed** | spine tokens per family (grep over all files of the family): `reach_one`: ParInv 0 / NumP 0 / OwnP 23; `stp_eq`: 0 / 0 / 24; `show (… == …) = _ from rfl`: 16 / 188 / 74; `bget_bset|getD_set` lemmas: 353 / 3 / 38; `omega`: 1,783 / 789 / 789; `obtain ⟨` 581 / 346 / 158. ParInv is memory-frame reasoning (353 set/get rewrites), NumP is literal dispatch, OwnP is walker steps. | What is shared: (a) UInt64 bound/arith facts (`omega` 3.4k calls: a `u64` simp-set or a `Bnd` normal form, reduces call-site hypotheses), (b) the literal-dispatch decider (`from rfl` 262×, ABSTRACT_SURVEY C already named it; a `simproc` for `(u a == u b)` literals), (c) the invariant style (see P7). A common `Machine` interface would add a layer without removing the three spines | (a)+(b) only: **estimate** −1.5k to −2.5k lines over the three families, not the −6k of "optimistic" | 4–6 d for (a)+(b) | low | none |
| **P7** | **Invariants as structures** | `ParInv.Rep` is a 14-way `∧` (ParInvState:142); `RS/RF/RV/RT` (OwnP1:67–91) 4-way to 11-way `∧`; `.2.2.2.2` projections: Own 169, Parser 152, bridge 8; ≥5-binder `obtain ⟨…⟩`: Parser 239, bridge 308, Own 53 | `structure Rep` with named fields, `@[simp]` projections; `obtain ⟨⟩` → `h.toks`. Mechanical, per-family; start with `ParInv.Rep` (used by all 48 ParInv files) and `OwnP1.RS/RF` (used by 31 files) | lines ≈ −300 to −600 (**estimate**: shorter obtains), more value in **adding a field** (new slot register, e.g. a new parser register) touching 0 projection chains instead of every `.2.2.2.2.k` | 3–5 d | low–medium (elaboration time of structure projections is usually ≤ conjunction) | none |
| **P8** | **Desugar passes: scope** | `Dsg` (`t10`, DsSpec 184 + DsSound 2,070 lines) rewrites `match` at token level using only paren depth, never operand boundaries | A token-level desugar works only when the rewrite needs no operand ends. `>` / `<=` need them (swap), type ascription changes typing (FRONTNARROW §3). So do not extend `Dsg` for comparisons; use the cmp table (P1). Keep `Dsg` for delimiter-found sugar (`match`, scope lines) | n/a | n/a | n/a | n/a |
| **P9** | **Self-hosting regeneration churn** | every feature in §1 rewrites 100–145 generated files (SrcLink Chk 54 + Data 55, Cert/Defs, LeanC) | not a proof pattern; note for planning: generated files are 0 review lines but a full rebuild. Batch several lexer-level features into one regeneration | build time per feature | process | none | none |

## 4. Evidence detail

**Why the swap design is the blocker, and what remains without it** (extends FRONTNARROW §4).
`ParSpec.pExpr` for `if`: `pBin a (nx) → pBin b (nx1) → pExpr t (nx2) → pExpr e (nx3)` returns `.ite code a b t e` with
`nx4`. A swap anywhere in the parser changes `nx` order (let slots in `a`/`b`), which every ParInv handler and the emitter
relation (`CG … SlotOk`) read as "slot = running count in source order". Without a swap nothing in the parser's numbering
changes: only `c = 23 ∨ c = 20` (ParSpec:152), `v108` (Par1:493), `ParRunExprMain` (4 literal tests), `ParInvExpr2` (2),
`ParSpecTail` (1) mention the codes (5 parser files). `Own` never inspects `cmp` (OwnSpec `.ite _ a b t e`). So the real
touch set for `>`, `>=`, `<=`, `!=` is: lexer (3 files, as `^^^`), the 5 parser files, `NumSpec.cmpG`, `SemCore.ev`, the
35 range literals (P1), Gen/Run templates (GenRef `ifHd` 51 uses, NdCG 4, NdCGv/t 1 each), `ExprSpec.iteX`/`Correct`
(the Lean-term side) and the ARM/RISC-V branch templates. **Open question not answered here** (needs a build): the Lean-term
side (`iteX`, `Ev`) must denote `a > b` / `a != b`; Lean's `>` unfolds to `<` with swapped arguments, so the bridge facts
should hold by `Iff.rfl`/`decide`, but this was not checked. Also: evaluation order of operands stays a, b, so no change to
which failure (cap vs stuck) is reported first.

**Layering evidence.** Layout (`LaySpec/Lay`, 1.9k lines) and the match desugar (`Dsg`) are the two passes added beside the
parser; both landed without touching ParInv. Both read the token/byte stream only. This is the cheap shape for any
feature whose meaning does not reach the AST (e.g. `private`, attributes, `namespace` lines: already there).

**What a new node kind costs today.** Add `Nd.foo`: ≈ 50 files with `Nd` pattern matches (§2), including NdSem 8
recursions, the Gen relation (`CG`, `CT`, `CGs`, plus `W`, `Ws` in GenWidth), the Run `EVS*/Cap*/NdCG*` families, the
SelfHost `MainBridge/Conv/ConvX/ConvF` layers (A: 4 copies per node), `Na`, `Ownership` (`chk` and OwnP8–22 per frame
kind), `NumSpec` (3 traversals) and bridge Gen/Close (4 properties × 14 emit cases). P4 helps the structural recursions,
ABSTRACT_SURVEY A/B/E the per-layer copies; neither helps Gen's byte-position relation (§2 `sIte` note).

## 5. Suggested order (all estimates)

1. P3 (tag names, 1–2 d, no risk) and P7 on `ParInv.Rep` / `OwnP1` (3–5 d): zero-risk mechanical, helps every later item.
2. P1 refactor (3–4 d), then one operator group at a time (`>`/`<=`/`>=`, then `!=`), each as its own commit with probes.
   The owner must approve the `SemCore.ev` ite clause and `Lex2Spec`/`ParSpec` edits.
3. P4 (5–8 d) before any new node kind (P2, structures, Int).
4. P5, P6(a)(b) as time allows.
Not recommended on this evidence: a unified `Machine` refinement framework (P6), token-level desugar of comparison
operators (P8).

## 6. Limits of this survey

No build was run (no toolchain in the session), so no elaboration times; every "saving" is an estimate from line counts
and counts of match sites; file counts for §2 are regex-based (±15%). The claim that `Own` is cmp-agnostic is from
`OwnSpec.chk` (`.ite _ a b t e`) and the 107 `.ite _` matches; the OwnP* range literals (OwnP1, OwnP3, OwnP13, OwnP26: 5
sites) were counted, not read. The Lean-term side (`ExprSpec.iteX`, `Correct`) and the ARM/RISC-V branch templates for
new comparisons were not examined in detail.
