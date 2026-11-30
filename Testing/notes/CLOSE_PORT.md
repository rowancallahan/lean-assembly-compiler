# CLOSE_PORT: CLOSE-B's checker-free files on EXPR-1's position names

Branch `keep_round1_close-port` = `keep_round1_pathnames` @3ea3fedb + `keep_round1_close-b` @53e46319 (loops wired
in as `RK.lp`, `nanoProg` rename; includes the loops branch @7645b84), with `bridge/Bridge/Close/*` ported to `N d i Γ x` / `auxEqs sig k d i Γ x` /
`kname d i` / `kbname d i tag`. No Spec/, con-leche or Main/ change (Main/ is identical to close-b @53e46319, so
`nano_close`'s statement is that commit's). Std axioms only, no sorry.

## What changed
- `Close/NTr`: `nok`, `auxRecs`, `ADel`, `ntr` take `d i` (def name, preorder index). Children are at the positions
  `GenNorm.N` / `auxEqs` use (`let`: v at `i+1+size t`, b at `i+1+size t+size v`; `Prod.casesOn`: v at
  `i+2+size (…Mo)`, body at `casesBodyPos`; `ite`: c, d, t, f at `i+4+…`, `i+3+…`, `i+2+…`, `i+1+…`; `.app f a`:
  `i+1`, `i+1+size f`). The proof is the old one with positions threaded.
- `Close/PDef`: `pdef_step` takes `d i` (any position). `Close/Kinds`: `pdStmt`, `pdB`, `kind_step` use `(n, 0)`.
- `Close/Gen`: `defRecs` reads `auxEqs sig kf (trName n) 0 ps.reverse b`. The assembly still uses names only via
  Nodup, freshness and `Gen.auxName?`.
- `Close/Loop*`: the zero / succ minors are at indices `iz` / `isu` of def `trName nS`. `LoopCk` has the extra
  parameter `iz`, `LoopEq` has `iz isu`, `stmtZ` / `stmtS` take their index. `loopZPos` / `loopSPos` are `defEqs`'
  `zP` / `sP`; `LoopGen.defEqs_loop` is stated at them. `LoopGen`, `LoopTemp` added to the `BridgeReal` roots.
- `Lists`, `Final`, `RecFold`, `Base`, `Ite`, `DeqHead`, `Pre*`: no change.

- Second round (pathnames @3ea3fedb, close-b @53e46319): `auxRecs` drops the ite decision term (as `auxEqs` now does)
  and `nok` checks that the decision term has no aux node (`auxRecs … dd` empty), which gives `ntr` its `ADel` there.
  `RK.lp` carries `iz isu`; `defRecs`' loop branch reads `auxEqs` at `loopZPos` / `loopSPos`; `LoopGroup` (`lpB`,
  `lp_out`) ported. `LoopDemo`'s guard reads `NanoTest.lp` (EXPR-1's rename of the test heads).
- `closeName`: unchanged. Aux names are now `nanoProg.<def>.k.<i>` / `.kbt.<i>` / `.kbe.<i>` (root `nanoProg`) and
  `m.k.<i>` (root `m`), both accepted. Its roots `k`, `kb` (the old hash names) are no longer produced.

## Checked (second round)
- `bridge/`: `lake build BridgeReal`; `Main/`: `lake build Joint` (915 jobs). Axioms as below.
- CloseE2E: `ProgCkN` true on all 14 programs (incl. loop, loopl, loopi, clash). LoopE2E: true on 3.
- **`PreOk` is FALSE on the checked-in `tinyg.ndjson`** (`preOkM` false). pathnames 9eb9db9 / a93c62c moved the
  test heads `f`, `lp` to `NanoTest.f`, `NanoTest.lp` in `fragPre` and in TinyG.lean; the stream was not
  re-exported (lean4export was not available here). After the re-export, `preNameRoots` needs the root `NanoTest`
  (and loses `f`, `lp`, `f_eq`, `lp_zero`, `lp_succ`): regenerate with Testing/denotes_real/PreRoots.lean.
  Cause not isolated further than "true before the pathnames merge, false after".

## Checked (first round, @d4c998e)
- `bridge/`: `lake build BridgeReal` passes (702 jobs). `Main/`: `lake build Joint` passes (909 jobs). `#print axioms Joint.nano_close`, `nano_close_loaded`, `Close.ntr`:
  propext, Classical.choice, Quot.sound.
- `Testing/denotes_real/CloseE2E.lean` (#eval, not a proof): PreOk true; ProgCk true on all 10 programs.
- `Testing/denotes_real/LoopE2E.lean`: `loopCkB` true on loop / loopl / loopi. `LoopDemo`'s `#guard` passes.
- Not checked: `JointCloseDM`, `JointCloseSail` (they need the 4.34.1 packages).

## Open
- **`ProgCk`'s `Nodup (recNames R)` conjunct is still a Bool check.** It looks provable now, not done here.
  `genClose` is `dedupRK`, so record keys are distinct by construction; what remains is (i) `k` vs `k.eq` and
  def vs aux vs `ite_*` names are disjoint (shape of `kname`/`kbname`, `GenNames.trName_nodot`, `shN` injective for
  the `.it` groups), and (ii) no two aux records share a key before dedup, which is `GenNames.allNames_nodup`
  (needs `o`'s names Nodup and dot-free: `Gen/DefTab`). (ii) matters because a dropped duplicate would otherwise
  surface as a failing `thmIn`, not as a failing Nodup.
