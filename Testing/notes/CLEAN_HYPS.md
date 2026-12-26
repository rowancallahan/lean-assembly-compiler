# CLEAN_HYPS: unused hypotheses and the last mechanical warnings

Branch `keep_round1_cleanhyps`, from `keep_round1_final-green` @ 52b8f82f. Lean 4.35.0-rc3, 4 cores / 15 GB.
Proof-side edits only: no `sorry` / `admit` / `native_decide` / axiom; nothing under `Spec/`; no trusted-read file
(TRUST_READ.md list), no compiler-source or generator-input file touched (`generated.py --check`: 222 as recorded,
`spec_check.sh`: matches). No headline statement changed.

## Warnings (distinct file:line:col)

| build | before | after |
|---|--:|--:|
| Main (`cd Main && lake build Joint JointLean`, full) | 52 | 27 |

| kind (Main) | before | after |
|---|--:|--:|
| unused hypothesis | 26 | 6 |
| unused section variable | 23 | 21 |
| `simpa` → `simp` | 1 | 0 |
| unused name (`extract_lets`) | 2 | 0 |

Root-only modules (not in the Main closure; built with `lake build Nano.Run.CapNode Nano.Run.EVSFin Nano.Run.CjUnique`):
5 more unused hypotheses removed (finCap_of, I_inj ×2, bpush_srun, bset_srun); 1 left (`ArmRA.o7_eq`).

## 1. Nano/Lib/Math.lean: 14 warnings, left

All 14 are unused pattern variables in the nano SOURCE text (`| 0, b, e, r => r` in `upowl`, `ugcdl`, `usqrtl`,
`umulmodl`, …). The file is the program text that `MathE2E.lean` and `math_diff.py` prepend and compile; the nano
subset has no `_` pattern (FEATURE_BLOCKERS.md row 14), so the fix is a language change, not a proof edit.
`MathProof.lean` (the proof file) has 0 warnings.

## 2. Unused hypotheses

FIXWARN.md lists 33 (it says 32) in 25 lemmas. Dropped here, statement and every call site: **26 in 19 lemmas**, and
**15 more in 11 lemmas** that became unused one level up.

| lemma (file) | dropped | call sites | what blocked it before |
|---|---|--:|---|
| `o3_eq` (Ownership/OwnPBase) | hg hn hd ha hb' | 1 | made the 5 bounds of `o3_ok` unused: dropped too (1 caller, OwnPFrame) |
| `tab1` (Ownership/OwnPProg) | hr | 2 | `r` was fixed by `hr`: caller now passes `(r := R.length)` |
| `m_close` (Parser/NumPMain) | hdd | 4 | made `hdd` of `m_col_lit` (NumPCol) unused: dropped too (1 caller) |
| `fin_idx` (Parser/ParInvCont) | hc | 1 | `c` was fixed by `hc`: caller passes `(bget H2 9)` |
| `hashRep_snoc` (Parser/ParInvHash) | hl | 1 | |
| `rep_cur` (Parser/ParInvHdr) | hl | 4 | positional callers |
| `local1_run` (Run/ExprEV) | hp hk | 1 | |
| `cgT_val` (Run/NdCGt) | hS | 7 | made `hS` of `cgT_const/loc/bin/pair/call/prim/loop` unused: dropped too (7 callers, NdCGm) |
| `slotAddr_lt` (Run/Templates) | hk | 6 | callers use `(nl := nl)` |
| `arg_buf`, `let_envI` (SelfHost/Bridge/MainBridgeNode) | hd; hfr | 6; 8 | |
| `prog_ok`, `prog_both`, `prog_fail`, `prog_three` (SelfHost/Bridge) | `∀ i (hi : i < n), …` → `∀ i, i < n → …` | 0 | same type; only the binder name is gone |
| `finCap_of` (Run/CapRun, root-only) | hP (and `lp`, `W`, `w`, which only `hP` fixed) | 2 | made `hP` of `fin1Cap`, `fin3Cap` unused: dropped too (2 callers, CapNode) |
| `I_inj` (Run/CjUnique, root-only) | hx hx' | 6 | |
| `bpush_srun`, `bset_srun` (Run/SafeRun, root-only) | hx0 | 1; 1 | |

Left (7 hypotheses, 6 lemmas):

| lemma | why |
|---|---|
| `tok_kw` (hts), Parser/ParInvStep | 31 call sites in 13 `ParInv*` files, where other sessions are adding syntax: every new parser case calls it. Do after those merge: delete `(hts : …)` and the third argument (`rts` / `.tsLen`) at each call. |
| `si_argName`, `si_mkLoop` (he), Parser/ParRunWFInv | not removable: the macro `si_auto` (hygiene off) names `he`; tried, `Unknown identifier he` |
| `push_run` (hr0), Run/Call.lean | trusted-read file |
| `cases_step` (hnC hnM), bridge/Close/DefThm | its only caller is in `Close/Kinds.lean`, a trusted-read file |
| `ArmRA.o7_eq` (hv), Run/ArmRA (root-only) | ARM target file (STRUCT-JBITS area) |

Parser files touched (hypothesis removal only, no other change): NumPMain, NumPCol, NumPWalk, ParInvCont, ParInvSelf,
ParInvHash, ParInvDefs, ParInvHdr, ParRunDef. A session that added a call to `m_close`, `m_col_lit` or `rep_cur`
with the old argument list has to delete one argument after merging.

## 3. Other Main-build warnings

Fixed (4): `omit [SetTheory V] in` for `pushAll_envList` (Close/NTr), `omit hmS in` for `encL_len` (Close/Sep, 1 caller);
`extract_lets w m at hok ⊢` → `extract_lets w m at hok; extract_lets at ⊢` (Codegen/GenTop `g56_res`: the names
were reported unused for the second location); `cases p <;> simpa using h` → `first | (simp; done) | simpa using h`
(Parser/ParRunDef:239: `simp` closes some of the cases, not all).

Left, 21 unused section variables:
* 15 in trusted-read files: GenIte ×8 and GenOps ×3 (`bin_add/mul/sub`, `hps`) are plain `omit`s (for GenOps:
  `omit hps in` + drop `hprog.sh` at GenMain.lean:98-100); Close/Rename `evl_ren`, Real/Conv `convL_sound`,
  Real/Engine `soundArgs`, Real/VType `evL_sh` are in `mutual` blocks (as below).
* 6 in `mutual` blocks outside trusted files: `lstA_view`, `svL_sh`, `args_sk`, `args_ann`, `argsTy_mono2`,
  `convL_mono2`. Linter false positives: the sibling theorem of the block uses the variable and this one calls the
  sibling, so the variable cannot be omitted.

## 4. `l10_sound` / `l10_eq`: remove or wire in? (not changed)

1. Today: `mC` gates on `C.l10 x == 1`, `mC_ne` extracts only `C.l10 x = 1`, and the headline gets `layOk` from
   `emitXs` (ChkEmit.lean:66). `LaySound*` (1,622 lines) is consumed by nothing outside Nano/Lexer.
2. Remove: no. It is the only proof that C's layout check is not WIDER than the spec; without it "C only rejects
   more" (TRUST.md) is an unproved sentence, and `l10_eq` also gives the other direction (C does not over-reject).
3. Wire into the headline chain: no. It would bring `x.length + 8 < 2^32` into a chain that does not need it, and
   the headline would still read `layOk` through `emitXs`, so no trusted definition goes away.
4. Worth doing only together with dropping the `layOk` check from `emitXs` (one trusted run-time check less): then
   `mC x ≠ [] → x.length + 8 < 2^32 → layOk x` (`mC_ne` + `l10_sound`, 3 lines next to `mC_ne`) becomes the link.
5. Until then: keep both as the stand-alone agreement result the README and TRUST.md already describe; if a consumer
   is wanted for regression only, add that 3-line corollary next to `mC_ne` (it changes no statement).

## Checks

`ROOT=1 Testing/scripts/main_checks.sh` at 4fd4533 (code identical to the final commit; only this note differs), 112 min: no FAIL.

- PASS: generated (222 as recorded), spec (16 files), joint (8 finals on [propext, Classical.choice, Quot.sound]), leanchecker --fresh Joint/JointLean, nocap, bridge (BridgeReal), close_e2e (16/16), prelude (pins hold), rv (77 pinned axioms; leanchecker JointCloseRV), root (8 theorems, axioms as pinned), selfhost, fuzz_lean, fuzz_qemu, fuzz_j, mathlib, leanc.
- SKIP: prelude_reexport (no leanexport), nk_lean (not in tree).
- NOT RUN: x86 (X86=1 needs ../deps/kraken, another repository, not reachable from this session); arm (needs the DeepMind model, same reason).
  Touched files in the ARM/x86 closures: Nano/Ownership/OwnPBase, OwnPFrame, OwnPProg; Nano/Parser/NumPMain, NumPCol, NumPWalk, ParInvCont, ParInvSelf, ParInvHash, ParInvDefs, ParInvHdr, ParRunDef; Nano/Run/ExprEV, EVSLeaf, EVSComp, EVSLoop, EVSTail, EVSFin, NdCGt, NdCGm, Templates, CapRun, CapNode, CjUnique, SafeRun; Nano/Codegen/GenTop; Nano/SelfHost/Bridge/MainBridgeNode, MainBridgeProg, MainConv, MainConvF, MainConvX. No changed lemma name is referenced from Arm/ or Testing/x86 (grep), so breakage there is unlikely but unverified.
- Separately: Main `lake build Joint JointLean` (962 jobs) and root `lake build Nano.Run.CapNode Nano.Run.EVSFin Nano.Run.CjUnique` succeed; no touched file is in TRUST_READ.md or generated.sha256.
