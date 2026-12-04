# LIB_SURVEY: how much general proof theory do we re-prove that a library already has?

Read-only survey, 2026-12-04, branch keep_round1_libsurvey (from keep_round1_proofclean). Only this file was added.
**Verified** = I ran it here with the real Lean 4.35.0-rc3 toolchain (downloaded from the lean4 GitHub release; scratch
files under the session scratchpad, not committed). **Unverified** = from web-search snippets or reasoning.

## 0. What could not be done
- No Mathlib, Batteries, CSLib or ComplexityLib source was fetched: `github.com/leanprover-community/mathlib4` and
  `github.com/leanprover/cslib` answered HTTP 403 from the agent proxy, and `reservoir.lean-lang.org` was unreachable
  (no response). I did not work around this (e.g. no raw.githubusercontent file fetches of those repos). So nothing below
  about those libraries was built or axiom-checked here; their facts come from web-search snippets and are marked unverified.
- No scratch project depending on any library was built. Only Lean core + Std (shipped in the toolchain) were tested.
- The root package (Sail RV model) and DeepMind ARM were not buildable here, so the statements were tested in isolation
  from their files, not rebuilt in place.

## 1. Inventory of hand-rolled general theory (statistics, 872 hand-written .lean files outside Arm/model, Testing/, generated)
Scan = my declaration parser (`scan.py`, scratchpad): 11,292 declarations / 128,077 lines; 7,687 theorems / 109,268 lines.
The category counts below are **keyword matches on the theorem statement** (theorems can fall in several categories, so
rows overlap and are upper bounds on "general"; most hits are about OUR definitions, not library-shaped statements).

| category | theorems | lines | biggest files (lines) |
|---|--:|--:|---|
| bit-level: BitVec / UInt64 / toNat / `&&&` / shifts | 2,757 | 40,588 | Lex2Sound 2,066, DsSound 1,774, GenRef 1,619 |
| List / Array / Option / Nodup / mem / getElem | 3,007 | 61,211 | GenRef 2,005, Lex2Sound 1,837, DsSound 1,611 |
| maps (findD, lookup, insert, HashMap) | 272 | 5,351 | Correct 340, Loop 339, Lex2Sound 302 (+ Regs.lean, below) |
| fuel / induction principle | 87 | 1,902 | MainTyP 192, Correct 156, ParRunHdr 146 |
| step / small-step / simulation | 807 | 19,413 | SafeRun 713, ParRunExprMain 571, ParInvHdr 538 |
| typing / substitution / WF | 238 | 4,834 | RenProg 174, AvoidSelf 172, Joint 154 |
| decidability / decEq boilerplate | 79 | 1,221 | RenProg 313, NokComplete 146 |

Stricter measure: theorems whose statement mentions **only** core types (List/Array/Nat/Int/Option/BitVec/UIntN/Fin/
String/HashMap) and no project definition: **195 theorems, 752 lines** (of these 149 bit-level, 553 lines: mostly ARM flag and
RISC-V/ARM encoding facts: Arm/apc/Apc/{Sym,Flags,Agree}, Nano/Base/Riscv/Steps, Nano/Run/{ArmRA,ArmTarget,CjUnique}; ~21
List lemmas, 165 lines). So the pure "library-shaped" lemmas are about **0.7% of proof lines**. The rest of the 109k
theorem lines are about our own functions (lexer/parser/emit/Ev/machine states) and no general library states them.

Specific hand-rolled generic structures (file → what):
- Byte encodings: `Spec/Encode.lean` `leN`/`unle`/`leN_length`/`unle_leN` (Spec is frozen: not touchable); `le8` defined 3×
  (Nano/Base/Compiler/Frame, Base/Riscv/Direct/MemModel, Lexer/Lex2Spec); `bytes4`/`bytes8`/`cat8_extract` (Mach, Mem8, Flat).
  Neither core 4.35 nor Std has a little-endian byte-list API (grep of Init+Std: no `toLEBytes`/`ofLE`-style names).
- Finite maps: `Nano/Base/Riscv/Steps/Regs.lean` 1,351 lines over `Std.ExtDHashMap` (31 copies of one proof; PROOF_AUDIT R1
  already plans −1,120 by a plain `xr` table, no library needed); `findD`/`lookup` lemmas in Parser/Expr.
- Fuel recursion: 5 near-identical parser fuel inductions (OwnWF, SelfOKP, MainTyP, DBPar, ParSerLen: 1,244 lines) and
  4 emit inductions (Gen/Calls, EmitScope, NoFuel, XshOk: 1,084 lines). Library-shaped, but over OUR mutual functions: no
  library has them; PROOF_AUDIT P2/P3 (own induction principle, −1,200 lines est.) is the fix.
- State machines / simulation: `Nano/Base/V2/Sim.lean`, `Nano/Run/SimW.lean`, Parser `ParRun*` small-step layers
  (`ParRunSmall`, `ParRunStar`), `SafeRun`. Hand-rolled `Star`/step relations; see CSLib below.
- Typing/substitution: bridge `Real/Engine`, `NanoLDen`, `Close/*` (typing engine for con-leche Expr). Over con-leche's Expr,
  not a library syntax.
- Decidability: `Arm/apc/Apc/Mach.lean` (23), `Blocks/*` (`dec_*` ARM decode lemmas, PROOF_AUDIT P5), mostly `deriving`-able.

## 2. Candidate libraries
| library | Lean pin | axioms | cost | covers (our categories) |
|---|---|---|---|---|
| **Lean core + Std (4.35.0-rc3)** | ours: it IS the toolchain | none added | zero | List/Array/Nat/BitVec/UInt/Option lemma bulk, `grind`/`omega`/`bv_omega`/`bv_decide`, `Std.HashMap`/`ExtDHashMap` lemmas, `List.lookup_*`, `eraseDups_append`, `IsSuffix.getLast`, `extractLsb'_append_extractLsb'`, `BitVec.append_extractLsb'_of_lt` (verified present in src/lean/Init, Std) |
| **Batteries** | tracks Lean releases; the 4.35 tag was not looked up (search found nothing) | none known (unverified) | small (few minutes); needs a `require` in the lakefile | extra List/Array/RBMap/BinaryHeap lemmas; much was upstreamed to core, so overlap with core grows. Unverified |
| **Mathlib** | pins its own toolchain; tag for 4.35 not verified | three standard axioms (unverified here) | ~100k+ modules' worth of olean; cache download or 30–60+ min build; forces exact toolchain/Mathlib lock; the repo's `moreLeanArgs --tstack=400000` and 19-min Main build would sit beside it | `Nodup`, `List.Pairwise`, `Finset`, `fin_cases`, `norm_num`, `Nat.testBit` lemmas, ZMod/BitVec bridge; covers the few generic list/nat lemmas but not our domain-specific ones |
| **CSLib** (leanprover/cslib, Lean CS library, launched 2026; paper arXiv 2602.04846) | unverified; built on Mathlib | unverified | Mathlib-sized dependency | LTS/`Cslib.Foundations.Semantics`, ReductionSystem, automata, lambda calculi, Turing machines, complexity-ish. The generic part of our `Star`/small-step/simulation layers could map to its LTS/reduction/simulation notions. Not checked against our definitions |
| **"ComplexityLib"** | the search found `@SamuelSchlesinger/complexitylib` on Reservoir: "Lean 4 formalization of computational complexity theory, built on Mathlib", **targets Lean v4.35.0-rc3**, depends on CSLib (per snippet, unverified); README claims `AxiomGuard` checks only the 3 standard axioms | claimed 3 standard (unverified) | Mathlib + CSLib | P/NP/SAT/Cook–Levin, time bounds. **Covers none of our categories** (we prove compiler correctness, not complexity classes). I am only guessing this is what "ComplexityLib" means |
| con-leche | already a dependency (bridge/) | its own | already paid | Expr/Env/Denotes; not general list/nat theory |

## 3. Overlaps actually checked (core 4.35.0-rc3, no extra library)
Method: copy our statement, try `first | simp | omega | grind | bv_omega` (or a named core lemma), and `#print axioms`.
Of 178 isolated generic statements that elaborate outside their files, **only 25 (88 lines) closed fully by one of those
automation calls with no `sorryAx`** (an earlier pass of mine reported 95; it was wrong because failures were mis-mapped,
so ignore that number). Those 25 are one-liners (ARM flag arithmetic, `bv5_cases`, `tmod*`, `uk*`) so the true saving is
about 60 lines after the call sites are kept.

| # | our lemma (file) | core replacement | lines | checked |
|--:|---|---|--:|---|
| 1 | `sub_vflag`, `sub_v`, `sub_c`, `imm0_v/c`, `*_res` (Arm/apc/Apc/Flags) | `simp`/`omega` (8 lemmas) | 51 | yes, axioms propext/choice/Quot.sound |
| 2 | `add_big` (Riscv/Steps/Step) | `simp`/`omega` | 6 | yes |
| 3 | `signExt_not` (Blocks/Reg), `bv5_cases` (GenRegs), `ext8_setWidth`, `tmod2/4/8`, `uk1..6`, `b01/b11`, `u_one`, `sub1_toNat`, `add_res12`, `toBV_ofNat` | simp / `bv_omega` / `omega` | ~31 | yes |
| 4 | `lookup_app` (NokComplete, 8) | `grind` (+`List.lookup_cons`) | 8 | yes, axioms 3 standard |
| 5 | `mem_dropWhile` (SrcLink, 9) | `grind [List.dropWhile]` by induction | 9 | yes, 3 standard |
| 6 | `last_of_suffix` (SrcLink, 5) | `List.IsSuffix.getLast` + `getLast?_eq_some_getLast`, 3 lines | ~3 | yes, propext, Quot.sound |
| 7 | `bytes8` (Mem8, 10), `bytes4` (Mach, 13), `cat8_extract` (Flat, 7) | `bv_decide` closes the 8-byte version; or `BitVec.extractLsb'_append_extractLsb'` | up to 30 | `bytes8` shape yes (3 standard); the other two untested |
| 8 | `eraseDups_len_le`/`_'`, `nodup_of_eraseDups`/`_'`, `eraseDups_of_nodup` (XshProg, ChkEmit, ParRunLoop; ~57 lines, 5 copies) | core has `List.eraseDups_append`; my `grind` attempt did not close them | ~0–40 | **no** (unproven; core 4.35 lacks `Nodup (eraseDups l)` by name) |
| 9 | `inj_of_nodup_map` (Base, 10), `eq_of_fst` (RecNodup, 11) | no core name found (`List.Nodup.of_map` unknown in 4.35) | 0 | **no** |
| 10 | `mapM_mem` (NoFuel, 15), `max_le1` (MainBridge6, 9), `rem_eq` (ArmTarget, 14), `J_inj` (CjUnique, 13) | not closed by my one-shot automation | 0 | **no** |
| 11 | `Regs.lean` 31 × `xval_insert_xk` (1,085 lines) | no library: a plain `xr : Fin 32 → Register` table (PROOF_AUDIT R1, mocked there) | −1,120 | R1 note, not rerun |
| 12 | `ParSpec`/emit fuel inductions (2,300 lines) | no library: write our own principle (P2/P3) | −1,200 est. | not run |

I could not produce a full "20 biggest" table: beyond the above, I found no further candidate whose library counterpart I
could name with confidence, and listing guesses would be fabrication. The strict-generic pool is 195 theorems / 752 lines,
and the largest of them are 8–21 lines each.

## 4. Bottom line
- **Library reuse alone removes about 100–250 proof lines (≈0.1–0.2% of 109k theorem lines)**, evidence: 25 one-liner
  statements verified closed (88 lines → ~25), ~50 more lines plausible by hand against core (`IsSuffix.getLast`,
  `extractLsb'_append…`, `eraseDups_append`). Upper bound if all 195 strict-generic theorems vanished: 752 lines (0.7%).
  The big-ticket reductions (Regs −1,120, fuel principles −1,200, dead code −3.4k) in PROOF_AUDIT need **no library**.
- **No library supplies our theory**: the proofs are about our lexer, parser, emitter, `Ev`, machine states and con-leche
  terms. A generic LTS/simulation notion (CSLib) could in principle restate the `Star`/simulation scaffolding, but that
  means re-deriving our statements over CSLib types, touching trusted/frozen definitions (Spec/ is frozen): cost far above
  the gain, and unverified here.
- **Cost of Mathlib/CSLib/ComplexityLib**: Mathlib-sized dependency, toolchain and Mathlib version lock (every Lean bump
  needs a matching Mathlib; today the Sail model and con-leche are already pinned to 4.35.0-rc3), the root package build
  already needs sibling checkouts, and every added import raises the TRUST_READ/axiom-audit surface. ComplexityLib covers
  none of our categories.
- **Recommendation: "Std/core only, plus cherry-picks by copying".** Do not add any `require`. Use core 4.35 automation
  (`simp`/`omega`/`grind`/`bv_omega`) to delete the 25 verified one-liners and swap the hand proofs in table rows 4–7.
  Leave Batteries out (not needed; unverified). Spend the effort on the PROOF_AUDIT items instead. If a future lemma needs
  something from Mathlib, copy that one lemma with attribution (Apache-2.0) and re-check axioms with `#print axioms`.
- Any change from this survey must keep `propext, Classical.choice, Quot.sound` only; the lemmas in rows 1–7 that I ran
  print exactly that subset (or less).

Sources (web search, unverified): arXiv 2602.04846 (CSLib), reservoir.lean-lang.org/@SamuelSchlesinger/complexitylib,
Lean 4.35.0 release notes (lean-lang.org/doc/reference/latest/releases/v4.35.0/).
