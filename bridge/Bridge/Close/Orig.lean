/- Bridge.Close.Orig (PROGCK-ALT-A): every program def is a record of `groupsOf kf o` with the generator's type and
value (`defIn … (tr (genDef …).ty) (tr (genDef …).val)`), from `progOkB` and the emitter's shape (`shapeB`). Replaces the `ProgCk` conjunct `o.all (defIn R …)`. -/
import Bridge.Close.Heads
import Bridge.Close.LoopGen
import Bridge.GenScope

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem gspine_eq : ∀ e : X, Gen.spine e = ExprSpec.spine e
  | .app f a => by simp only [Gen.spine, ExprSpec.spine, gspine_eq f]
  | .bv _ | .c _ _ | .lam _ _ | .pi _ _ | .lt _ _ _ _ | .nat _ => rfl

theorem lamTele_lamX' {b : X} (hb : ∀ t c, b ≠ .lam t c) : ∀ ts : List X, Gen.lamTele (Gen.genDef.lamX' ts b) = (ts, b)
  | [] => by
    cases b with
    | lam t c => exact absurd rfl (hb t c)
    | _ => rfl
  | t :: ts => by
    show Gen.lamTele (.lam t (Gen.genDef.lamX' ts b)) = _
    simp only [Gen.lamTele, lamTele_lamX' hb ts]

theorem xsh_nonlam {sig : String → Option (List Sh × Sh)} {k : Nat} {Γ : List Sh} {b : X} {s : Sh}
    (h : xsh sig k Γ b = some s) : ∀ t c, b ≠ .lam t c := by
  rintro t c rfl
  cases k <;> simp [xsh] at h

theorem tr_ty {ps : List Sh} {res : Sh} :
    tr (Gen.genDef.piX' (ps.map shTy) (shTy res)) = piV (ps.map trS) (trS res) := by
  rw [tr_piX', List.map_map]; rfl

/-- the own record of an accepted def, with the generator's type and value -/
theorem own_rec (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    (h : Gen.entryOkB sig kf (n, ty, val) = true) (hsh : shapeB (n, ty, val) = true) :
    ∃ L x, defRecs sig kf (n, ty, val) = L ++ [x] ∧ True ∧ x.key = trName n ∧
      ∃ hint, Ent.d (trName n) (tr (Gen.genDef n ty val).1.ty) (tr (Gen.genDef n ty val).1.val) hint ∈ x.toG := by
  unfold Gen.entryOkB at h
  unfold shapeB at hsh
  unfold defRecs
  simp only at h hsh ⊢
  cases hs : sigTy ty with
  | none => rw [hs] at h; cases h
  | some p =>
    obtain ⟨ps, res⟩ := p
    rw [hs] at h hsh; simp only [Bool.and_eq_true, beq_iff_eq] at h hsh ⊢
    cases hb : strip ps.length val with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h hsh; simp only [Bool.and_eq_true, beq_iff_eq] at h hsh ⊢
      obtain ⟨hty, hval, hlh⟩ := hsh
      have hbo := h.2
      unfold Gen.bodyOkB at hbo
      split
      · rename_i ls Mo fi z T s
        have hc : ps.reverse[fi]? = some Sh.nt := by
          simp [GenR.noNC, GenR.outside] at hbo
          exact hbo.1.1.1.1.1.1
        rw [ite_eq_left hc]
        refine ⟨_, _, rfl, trivial, lp_key .., ?_⟩
        -- the generator's loop def
        obtain ⟨hfi, hhd⟩ := hc
        cases ps with
        | nil => simp at hhd
        | cons p rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hfi
          subst hfi
          cases Mo with
          | lam M0 R =>
            simp only [loopHeadB, Bool.and_eq_true, beq_iff_eq] at hlh
            obtain ⟨rfl, rfl⟩ := hlh
            rw [hval, hty]
            have hv : tr (Gen.genDef n (Gen.genDef.piX' ((mv cj (Sh.nt :: rest)).map shTy) (shTy res))
                (Gen.genDef.lamX' ((mv cj (Sh.nt :: rest)).map shTy)
                  (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv rest.length)) z)
                    (.lam T s)))).1.val = loopValX n rest res z s :=
              genDef_loopVal n (Gen.genDef.piX' ((mv cj (Sh.nt :: rest)).map shTy) (shTy res)) rest res M0 T z s
            have hgt : (Gen.genDef n (Gen.genDef.piX' ((mv cj (Sh.nt :: rest)).map shTy) (shTy res))
                (Gen.genDef.lamX' ((mv cj (Sh.nt :: rest)).map shTy)
                  (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv rest.length)) z)
                    (.lam T s)))).1.ty = Gen.genDef.piX' ((mv cj (Sh.nt :: rest)).map shTy) (shTy res) := by
              simp only [Gen.genDef]; split <;> rfl
            refine ⟨.regular 1, ?_⟩
            rw [hv, hgt, tr_ty]
            simp only [RK.toG, List.tail_cons]
            exact List.mem_cons_self
          | _ => simp [loopHeadB] at hlh
      · rename_i hnl
        refine ⟨_, _, rfl, trivial, pd_key .., .regular 1, ?_⟩
        have hnl' : ∀ t c, b ≠ .lam t c := xsh_nonlam h.1
        have hls : Gen.loopShape val = none := by
          unfold Gen.loopShape
          rw [hval, lamTele_lamX' hnl']
          simp only
          split
          · rename_i R j z s heq
            have := spine_eq' ((gspine_eq b).symm.trans heq)
            simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil] at this
            exact absurd this (hnl _ _ _ _ _ _)
          · rfl
        have hg : (Gen.genDef n ty val).1 = ⟨n, ty, val⟩ := by simp only [Gen.genDef, hls]
        rw [hg]
        simp only [RK.toG]
        show Ent.d (trName n) (tr ty) (tr val) _ ∈ _
        rw [hty, tr_ty, hval, tr_lamX', List.map_map]
        exact List.mem_cons_self

/-- **every program def is recorded with the generator's type and value** -/
theorem orig_rec {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true)
    (hsh : o.all shapeB = true) :
    ∀ e ∈ o, defIn (groupsOf kf o) (trName e.1) (tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty)
      (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) = true := by
  intro e he
  have hent := (by simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1 e he :
    Gen.entryOkB (sigOf o) kf e = true)
  obtain ⟨n, ty, val⟩ := e
  obtain ⟨L, x, hdr, -, -, hint, hm⟩ := own_rec (sigOf o) kf n ty val hent (List.all_eq_true.mp hsh _ he)
  obtain ⟨g, hg, rfl⟩ := gen_mem (List.mem_flatMap.mpr ⟨_, he, hdr ▸ List.mem_append_right _ List.mem_cons_self⟩)
  unfold defIn
  exact List.any_eq_true.mpr ⟨_, hg, List.any_eq_true.mpr ⟨_, hm, by simp⟩⟩

end Bridge.Close
