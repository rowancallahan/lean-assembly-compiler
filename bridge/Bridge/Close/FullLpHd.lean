/- Bridge.Close.FullLpHd (PROGCK-ALT-A): `hdBs` of `lpPartsK_full`: the heads of a loop's succ-arm aux records agree
with the full table, since those records' entries are entries of the loop's `.lp` record, a generated record
(`hd_rec`). -/
import Bridge.Close.FullLpCtx
import Bridge.Close.Hd
import Bridge.Close.Heads
import Bridge.Close.RecNodup

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- the loop's `.lp` record is a record of its def -/
theorem lp_mem_defRecs {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s)
      (.regular 1) ∈ defRecs (sigOf (renameProg o)) kf e := by
  unfold defRecs
  rw [hc.sig]; simp only; rw [hc.body]; simp only
  rw [if_pos hc.shape]
  simp [lpSAux]

/-- **`hdBs`**: the succ arm's aux records' entries pass `hdB` at the full table -/
theorem hdBs_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG).all (fun g => g.all (hdB (lpT o kf))) = true := by
  obtain ⟨src, h⟩ := hc.emit
  have hy := List.mem_flatMap.mpr ⟨e, hc.mem, lp_mem_defRecs hc⟩
  obtain ⟨g, hg, hge⟩ := gen_mem hy
  have hnm := recNames_emitXs h kf
  refine List.all_eq_true.mpr fun g' hg' => List.all_eq_true.mpr fun en hen => ?_
  refine hd_rec hc.prog hnm.1 hnm.2 g hg en ?_
  rw [hge]
  simp only [RK.toG]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨g', hg', hen⟩))

end Bridge.Close
