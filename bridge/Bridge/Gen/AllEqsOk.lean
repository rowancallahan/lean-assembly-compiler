/- Bridge.Gen.AllEqsOk: every equation `defEqs` stores for an `entryOkB` def passes `Thm.ok` (own equations by
`defEqs_ok`, aux equations by `auxEqs_ok`). -/
import Bridge.Gen.DefEqsOk
import Bridge.Gen.AuxEqsOk

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases

theorem defEqs_all_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {ty v : X} (hsn : sig n = sigTy ty) (he : Gen.entryOkB sig kf (n, ty, v) = true)
    (hK : ∀ t ∈ defEqs sig kf (n, ty, v), ∀ m h, Gen.auxHead t = some (m, h) → fragTab ph m = some h) :
    ∀ t ∈ defEqs sig kf (n, ty, v), ThmE ph t := by
  have he' := he
  unfold Gen.entryOkB at he'
  simp only at he'
  split at he'
  · rename_i ps res hty
    have hflat : ∀ g ∈ ps.reverse, flatSh g = true := by
      have := hsig n ps res (by rw [hsn, hty]); intro g hg; exact this.1 g (List.mem_reverse.1 hg)
    split at he'
    · rename_i b hb
      simp only [Bool.and_eq_true, beq_iff_eq] at he'
      obtain ⟨hx, hbo⟩ := he'
      have hKsub : ∀ {Γ' : List Sh} {x : X} {p : Nat}, (∀ t ∈ auxEqs sig kf (trName n) p Γ' x, t ∈ defEqs sig kf (n, ty, v)) →
          KTab sig ph kf (trName n) p Γ' x := fun hs t ht => hK t (hs t ht)
      have hbo' := Gen.bodyOk_of hbo
      rcases hbo' with ⟨hnc, -⟩ | ⟨ls, Mo, fi, z, T, s, rfl, hfi, hhd, hncz, hncs, hxz, hxs, hscz, hscs⟩
      · -- plain body
        have ⟨hm, hsub⟩ := defEqs_plain (sig := sig) (k := kf) (n := n) hty hb hnc
        intro t ht
        unfold defEqs at ht
        simp only [hty, hb] at ht
        split at ht
        · simp [noNC, noNC_apps, outside] at hnc
        · rcases List.mem_cons.1 ht with rfl | ht
          · exact defEq_plain_ok hdef hres hsig (by rw [hsn, hty]) hx hnc (hKsub hsub)
          · exact auxEqs_ok hdef hres hsig _ 0 _ b res hflat hx hnc (hKsub hsub) t ht
      · -- loop body
        have ⟨hz, hsu, hsubz, hsubs⟩ := defEqs_loop (sig := sig) (k := kf) (n := n) hty hb hfi hhd
        have hflatS : ∀ g ∈ (Sh.nt :: ps.reverse), flatSh g = true := by
          intro g hg; rcases List.mem_cons.1 hg with rfl | hg
          · rfl
          · exact hflat g hg
        intro t ht
        unfold defEqs at ht
        simp only [hty, hb, ExprSpec.apps, List.foldl_cons, List.foldl_nil, hfi, hhd, and_self, ite_true,
          List.cons_append, List.mem_cons, List.mem_append, List.nil_append] at ht
        obtain ⟨rest, rfl⟩ : ∃ rest, ps = Sh.nt :: rest := by
          cases ps with
          | nil => cases hhd
          | cons p rest => cases hhd; exact ⟨rest, rfl⟩
        have hsn' : sig n = some (Sh.nt :: rest, res) := by rw [hsn, hty]
        rcases ht with rfl | rfl | ht | ht
        · exact defEq_zero_ok hdef hres hsig hph hsn' hxz hncz (hKsub hsubz) hscz
        · exact defEq_succ_ok hdef hres hsig hph hsn' hxs hncs (hKsub hsubs) hscs
        · exact auxEqs_ok hdef hres hsig _ _ _ z res hflat hxz hncz (hKsub hsubz) t ht
        · exact auxEqs_ok hdef hres hsig _ _ _ s res hflatS hxs hncs (hKsub hsubs) t ht
    · cases he'
  · cases he'

end Bridge.Gen.InferN
