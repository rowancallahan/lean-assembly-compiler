# CLOSE_PORT: CLOSE-B's checker-free files on EXPR-1's position names

Branch `keep_round1_close-port` = `keep_round1_pathnames` @225217d + `keep_round1_close-b` @9974c94 (PreludeOk)
+ `keep_round1_close-b-loops` @7645b84, with `bridge/Bridge/Close/*` ported to `N d i Γ x` / `auxEqs sig k d i Γ x` /
`kname d i` / `kbname d i tag`. No Spec/, con-leche or Main/ change (Main/ is identical to close-b @9974c94, so
`nano_close`'s statement is unchanged). Std axioms only, no sorry.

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

## Checked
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
- `defRecs` covers non-loop defs only (as on close-b): `auxEqs … 0 …` on a loop body reaches the zero minor
  (at `zP`) but not the succ minor (under a `.lam`). The loop steps are not yet in `genClose` / `ProgCk`.
- close-b's own `Close/Loop.lean` @9974c94 calls `ntr` without the Stores / DeqOk arguments, so it cannot build
  against that branch's NTr (read from the source, not built there); the loops branch's version is the one ported.
