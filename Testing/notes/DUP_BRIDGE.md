# DUP_BRIDGE: one copy of each duplicated lemma in `bridge/`

Branch `keep_round1_dupbridge`, from `keep_round1_final-green` @ 4d632733. Scope: `bridge/` only (no file under `Nano/`,
`Spec/`, `Main/` changed). Candidates: `Testing/notes/FIXDEAD.md` "Left, and why", `review/bridge-close.md` 3.1-3.3,
`review/bridge-gen-real.md` 3.3, 3.8, and the finder below.

## Numbers

| | before | after |
|---|--:|--:|
| duplicate groups (`Testing/scripts/dups_bridge.py`, last line) | 70 (155 copies) | 28 (61 copies) |
| of the 28 left: a copy is trusted / false positive / left (see "Left") | | 17 / 3 / 8 |
| `bridge/Bridge` `.lean` files | 204 | 206 |
| `bridge/Bridge` `.lean` lines | 41,740 | 41,161 (−579) |
| `git diff --shortstat` over `bridge/` | | 82 files, +806 / −1,373 |
| `cd bridge && lake build`, cold for the bridge modules (con-leche already built), 4 cores, same host | 3m52s wall, 11m39s user (796 jobs) | 3m53s wall, 11m55s user (798 jobs) |
| files in `Gen/` that import `Close/` directly | 3 | 2 (`ProgCkFacts`, `ShapeB`, both `Close.Gen`) |

Build time must not grow by more than 5%: wall +0.4% (232 s → 233 s), user time +2.3%; one run each. An earlier run of the
nearly final tree gave 225 s, so the difference is within run-to-run noise: not slower, not faster.

## The finder

`python3 Testing/scripts/dups_bridge.py [--names]`. It drops comments and whitespace, replaces binder names by their
position and drops namespace prefixes, then groups declarations: `A` same statement and body, `B` same statement and
another proof. Per group: uses, the import relation between the copies, the largest module all copies import (a host).
`--names` adds same-name declarations with different statements (to read; many are different lemmas). A copy is marked
`trusted` when its file is a statement / spec / pinned file or the declaration is listed in `Testing/notes/TRUST_READ.md`.

What it cannot see: copies that differ in argument order or in notation (`x.uses k` / `X.uses k x`). Those were found
with `--names` and by reading (`renX_lift`, `renX_uses`, `renX_dropHead`, `nameRoot_str`, `closeTab_pre`).
It strips namespaces, so two definitions with the same text over different local names are reported as one group
(`tab`, `eqs`, `ty0` / `ty_closed` in `Real/Nano*Den`: different tables, not duplicates).

## New shared files (chosen from the import graph)

| file | imports | holds |
|---|---|---|
| `bridge/Bridge/Common/Ren.lean` | `Close.Rename` (which imports only `Nano.Expr.Correct`), `GenR`, `Gen.NamesOk` | the renaming's own facts: `renX_lift`, `renX_inst`, `renX_uses`, `renX_dropHead`, `renX_eq_app` / `_lam` / `_bv` / `_c`, `renN_eq_of`, `renN_head`, `renN_pc`, `renN_ite`, `renN_casesOn`, `renDom_res`, `renN_res`, `renX_c`, `renX_shTy`, `noNC_renX`, `Gen.renN_renS`, `Gen.renameProg_names` |
| `bridge/Bridge/Close/Common.lean` | `Close.Gen`, `Close.Restrict`, `Close.RecFold` (all already below every user) | `str_ne_self`, `ndep`, `nameRoot_str`, `DefNm`, `auxLike`, `auxNameOf_eq`, `cnsts`, `avoidC_iff`, `allCE`, `noC_of_allC'`, `lastArg_apps_bvar`, `bvarsE_bvar`, `lastArg_apps_append`, `shOfE_trS`, `itRK_it`, `closeTab_pre`, `ddStep`, `dedupRK_eq`, `dd_prefix`, `dd_mem`, `dd_cover`, `flat_names`, `fragEqs_close` |

No import closure grew except by the new file itself: every user of `Common/Ren.lean` already imported `GenR` and
`Gen.NamesOk`; `Gen/IteThmsOk` gained `Gen.InferN.Ite` (one module). A first version put `renN_renS` in `Gen/NamesOk`
with a new `Gen → Close.Rename` import; it was moved to `Common/Ren.lean` instead.

Existing files that received the one copy: `GenNorm.lean` (`sc_trS`), `Real/Conv.lean` (`Engine.sc_inst`),
`Real/TabMono.lean` (`TabExt`, `infer_ext`, `chkArgs_ext`), `Gen/InferN.lean` (`sortOf`, `substB_inst_trS`),
`Gen/Frag.lean` (`kname_aux`, `kbname_aux`).

## Unified (kept name ← deleted copies)

Rename lemmas: `renX_lift`, `renX_inst`, `renX_uses`, `renX_dropHead` ← `DdRen`, `LpSdd.*`; `renX_eq_app` ←
`renX_app_inv`, `LpSdd.renX_eq_app`, private `FullLpSann`; `renX_eq_c` ← `renX_c_inv`, `LpSdd.renX_eq_c`, private
`FullLpSann`; `renN_pc` ← `renN_prod`; `renN_ite` ×3; `renN_casesOn` ×2; `renN_res` ← `ShapeB.renN_fix`; `renX_c` ×2;
`renX_shTy` ×3 (the `AvoidSelf` copy took a `shNames` hypothesis; its two callers have `reserved`, `shNames` is gone);
`noNC_renX` ×2; `renDom_res` ← `RenProg.hD_of`; `Gen.renS` ← `RenProg.renS`; `Gen.trName_renS` ←
`ProgCkFacts.trName_renS`; `Gen.renN_renS` ×2; `Gen.renameProg_names` ×2.

`Close/` (the copies behind `P`, `LpSdd`, `NokC`, `private`): `itRK_it` ×3; `str_ne_self` ← `strNe`, `P.str_ne`,
`str_ne_self'`; `nameRoot_str` ×2; `closeTab_pre` ×2; `ndep` ← `nsz`; `DefNm` ← `PShape`; `auxLike` ← `auxShaped`,
`P.auxish`; `auxNameOf_eq` ← `auxNameOf_some`; `cnsts` ← `csE`, `csK`; `avoidC_iff` ← `avoidC_iffK`; `allCE` ←
`P.allCP`, `cOk`; `noC_of_allC'` ×2 and `noC_of_cOk`; `lastArg_apps_bvar`, `bvarsE_bvar`, `lastArg_apps_append` ×2;
`shOfE_trS` ×2; `ddStep` ← `ddStepE`, `dstep`; `dedupRK_eq` ← `dedupRK_foldl`; `dd_mem` ← `dfold_elems`; `dd_cover` ←
`dfold_eq`; `flat_names` ← `lp_flat_names`; `all_congr_mem` ← `all_congr'`; `DeqAv` ← `DeqOff`; `xcs` ← `xcsA` (and
`xcs_eq`, then trivial); `avoidX_xcs` ← `avoidX_consts`; `tabB_nil` ← `tabB_nil'`; `NokC.ddAllB_sub` ←
`LpSdd.sub_ddAllB`; `NokC.ddAll_of` ← `LpSdd.ddAll_of`; `nok_app` (`NTr`) ← the `NokComplete` copy; `defNm_str_ne` ←
`pshape_ne_str`; `fragEqs_close` ← `fragEqs_cOk`.

`Gen*` / `Real`: `GenNorm.sc_trS` ← `GenIte.sc_trS`; `Engine.sc_inst` ← `TySubst.sc_inst`, `InferN.sc_inst`;
`TabMono.TabExt` ← `NokC.TabExt`, `ProgCkFacts.Ext`, with `infer_ext`, `chkArgs_ext` ×2; `GenNorm.mapM_some` ← the
`NokComplete` copy; `Gen.kname_aux`, `Gen.kbname_aux` ← `InferN.auxName_kname`, `InferN.auxName_kbname`, the `Stored`
copies; `InferN.substB_inst_trS` ← `ite_substB_inst`, `InferN.closed_trS`; `InferN.sortOf` ← `itmSort`, `Close.shT`;
`InferN.sortOk` ← `itmSortOk`; `InferN.ite_inf_trS` ← `itm_inf_trS`; `XshProg.sigTy_shTy` ← `RenProg.sigTy_shTy`;
`GenIte.apps_spine` ← `RenProg.apps_spine`; `GenCases.trName_u64` ← `trName_u64b`; `GenNorm.lookup_append_none`,
`Gen.lookup_append_some` ← the `ProgCkFacts` copies.

## The primitive-name list

The nine names `["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"]` were retyped as a literal in
`Real/VType.lean` (2), `Gen/XshProg.lean`, `Gen/XshOk.lean` (the 3 in `Typed.lean` went with FIXDEAD). Same content and
order as nano's `ExprSpec.primNames` (`Nano/Expr/ExprSpec.lean:385`), so the four now say `primNames`; `prim_names`
(the list is disjoint from `resNames`) moved to `VType.lean`, where the same fact was re-decided inline.
`VType.binNames` was a copy of `ExprSpec.binNames` (same 10 names, same order; the `VType` copy is not in the trusted
read, the `ExprSpec` one is): deleted, users say `ExprSpec.binNames`.

Not the same list, left: `Gen.Calls.FL` and `Close.emitConsts` (same 70 names, different order; both are used as
lists); `Gen.ProgAll.builtinsL` is a copy of `Close.builtins`, which is in the spec file `Close/Rename.lean` (below).

## Left (the 28 groups the finder still prints, and what `--names` showed)

| item | why |
|---|---|
| `Close.loopZPos` / `loopSPos`, `Close.pu` / `pv`, `Gen.bufC` / `GenBuf.bufC`, `sucC` ×2 / `Close.succT`, `L1` ×3, `nm`, `nm2`, `lu`, `pu`, `apps`, `nev`, `piV`, `li` / `lu1` / `lw`, `zC` / `zeroC` (16 groups) | a copy is a definition of the headline's trusted read (`TRUST_READ.md`) or is used in `Close/Gen.lean` / `PreludeX.lean`. `loopZPos` and `bufC` were unified and then restored for this reason. Needs the owner (and `Real/Consts.lean`, bridge-gen-real 3.2) |
| `Close.builtins` / `Gen.ProgAll.builtinsL` (same 30 names, same order) | `Rename.lean` is a spec file, and `ProgAll` does not import it |
| `recDs_mem_ds` (`Lists`) / `mem_recDs` (`LoopTemp`) | the copy to delete is used in `Close/Final.lean` (statement file, kept byte-identical) |
| `tab` ×3, `eqs` ×2, `ty0` / `ty_closed` | not duplicates (different tables under the same local names) |
| `emit_calls` / `emit_sc` / `emit_ok` (and `emit_cl` ×4) | same shape over three different predicates: one induction principle, needs design (bridge-close 3.4) |
| `u64X` / `U`, `natX` / `NX`, `lu8X` / `LU8` | `Gen/BufPrelude` against demo files `Real/NanoL`, `NanoF`, `NanoTiny`; goes with the demo move (bridge-gen-real 3.5) |
| `lfree_trS` / `letFree_trS`, `uses_dropHead` / `nu_dropHead`, `decHead_eq` / `decHead_shape` | each proof rests on its own file's helper chain (`lfree_tr` / `GP_trS`, `uses_inst0` / `uses_inst`, `apps_spine` / `spine_eq'`); moving one needs the chain moved first |
| same name, different statement (`--names`): `P.wfk_piV'` / `wfk_piV'`, `FullLpN.str_ne`, `AvoidSelf.renX_piX'` / `ShapeB.renX_piX'` (and `lamX'`), `substB_comp`, `substB_apps`, `xsh_le`, `lookup_none_of`, `mapM_mem`, `splitDots_nodot`, `auxHead_name` ×3, `closeTab_ext` ×2, `progOkB_mono` ×2, `annOk_ren` ×2, `N_app`, `consts_apps`, `apps_snoc`, `spine_apps` | argument order or hypothesis differs, or they are different lemmas; not merged mechanically |
| namespaces `Bridge.Close.P`, `LpSdd` | still hold their own lemmas (`P.wfk_piV'`, `LpSdd.ddAll_ren`, …); dropping them is bridge-close 3.3 |
| `Gen/ProgCkFacts`, `Gen/ShapeB` import `Close.Gen` | layering: the two files belong in `Close/` (a rename of two modules and ~20 import lines; not done) |

## Verification

Container: 4 cores / 15 GB, Lean 4.35.0-rc3 (elan), con-leche 3b37939f. No `../deps/sail-riscv-lean-435`, so `ROOT=1`
was not possible.

| step (at 1151224, the last change to a `.lean` file) | result |
|---|---|
| `cd bridge && lake build` | exit 0, 798 jobs; 35 warnings (36 before) |
| `Testing/scripts/main_checks.sh` (no `ROOT`) | no FAIL, 28 min |

`main_checks.sh` lines: PASS generated (222 as recorded), spec, joint (`cd Main && lake build Joint JointLean`; 8 finals on
`[propext, Classical.choice, Quot.sound]`), leanchecker (`--fresh Joint`, `JointLean`), nocap, bridge, close_e2e
(16/16 fragments all true; PreOk true for prelude and closePre), prelude (`check_prelude.sh`: pins as recorded, ACCEPTED,
PreOk true), selfhost (SELFHOST GATE PASSED), fuzz_lean, fuzz_qemu, fuzz_j, leanc.
SKIP prelude_reexport (no `leanexport`), arm, x86, rv, root, mathlib (the last three need the Sail checkout), nk_lean.

Not edited: `Spec/`, vendor models, generated files, `Close/{Gen,Final,Prelude,PreludeX,PreNames,Rename}.lean`,
`Real/Tr.lean`, `Gen/Prog.lean` (`git diff 4d632733 --stat` over them is empty). No declaration listed in
`TRUST_READ.md` was deleted, renamed or re-stated (checked by name against the diff; `TRUST_READ.md`'s line numbers for
`GenNorm`, `Conv`, `Frag`, `VType`, `TabMono` shift, as they already had). No `sorry`, `admit`, `native_decide`, new
axiom.

NOT verified: `ROOT=1` targets (root package, RISC-V headline), `ARM=1`, `X86=1`. `bridge/` sources are compiled by
`Main/` (checked) and are not imported by `Arm/` or `Testing/x86/`.
