/- Bridge.Close.Orig (PROGCK-ALT-A): every program def is a record of `groupsOf kf o` with the generator's type and
value (`defIn … (tr (genDef …).ty) (tr (genDef …).val)`), from `progOkB`, distinct dot-free names and the
emitter's shape (`shapeB`). Replaces the `ProgCk` conjunct `o.all (defIn R …)`. -/
import Bridge.Close.Heads
import Bridge.Close.LoopGen
import Bridge.Check

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- a def's own record comes last and survives the dedup -/
theorem own_survives {kf : Nat} {o : List (String × X × X)} (hn : NamesOk o) {e : String × X × X} (he : e ∈ o)
    {L : List RK} {x : RK} (hdr : defRecs (sigOf o) kf e = L ++ [x]) (hL : ∀ y ∈ L, isOne y.key = false)
    (hx : x.key = trName e.1) : x ∈ genClose kf o := by
  obtain ⟨oa, ob, ho⟩ := List.append_of_mem he
  have hnd := hn.1
  rw [ho] at hnd
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
  have hone : isOne (trName e.1) = true := by rw [trName_nodot (hn.2 _ he)]; rfl
  unfold genClose
  rw [ho, List.flatMap_append, List.flatMap_cons, ← ho, hdr]
  rw [show oa.flatMap (defRecs (sigOf o) kf) ++ ((L ++ [x]) ++ ob.flatMap (defRecs (sigOf o) kf)) =
      (oa.flatMap (defRecs (sigOf o) kf) ++ L) ++ x :: ob.flatMap (defRecs (sigOf o) kf) by simp]
  apply dedup_first
  intro y hy hyk
  rw [hx] at hyk
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨e', he', hy'⟩ := List.mem_flatMap.mp hy
    have he'o : e' ∈ o := ho ▸ List.mem_append_left _ he'
    rcases defRecs_keys _ kf e' y hy' with h | h
    · rw [hyk, trName_nodot (hn.2 _ he'o), trName_nodot (hn.2 _ he)] at h
      injection h with _ h
      exact hnd.2.2 _ (List.mem_map.mpr ⟨e', he', rfl⟩) _ List.mem_cons_self h.symm
    · rw [hyk, hone] at h; cases h
  · have := hL y hy; rw [hyk, hone] at this; cases this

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
    ∃ L x, defRecs sig kf (n, ty, val) = L ++ [x] ∧ (∀ y ∈ L, isOne y.key = false) ∧ x.key = trName n ∧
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
      have hL : ∀ (zE : List Thm) (tE : List Thm), ∀ y ∈ zE.filterMap itRK ++ tE.filterMap thmRK,
          isOne y.key = false := by
        intro zE tE y hy
        simp only [List.mem_append, List.mem_filterMap] at hy
        rcases hy with ⟨t', -, ht'⟩ | ⟨t', -, ht'⟩
        · exact isOne_key_it ht'
        · exact isOne_key_thm ht'
      split
      · rename_i ls Mo fi z T s
        have hc : fi + 1 = ps.length ∧ ps.head? = some Sh.nt := by
          simp [GenR.noNC, GenR.outside] at hbo
          exact hbo.1.1.1.1.1.1
        rw [if_pos hc]
        refine ⟨_, _, rfl, hL _ _, lp_key .., ?_⟩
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
            have hv : tr (Gen.genDef n (Gen.genDef.piX' ((Sh.nt :: rest).map shTy) (shTy res))
                (Gen.genDef.lamX' ((Sh.nt :: rest).map shTy)
                  (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv rest.length)) z)
                    (.lam T s)))).1.val = loopValX n rest res z s :=
              genDef_loopVal n (Gen.genDef.piX' ((Sh.nt :: rest).map shTy) (shTy res)) rest res M0 T z s
            have hgt : (Gen.genDef n (Gen.genDef.piX' ((Sh.nt :: rest).map shTy) (shTy res))
                (Gen.genDef.lamX' ((Sh.nt :: rest).map shTy)
                  (.app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M0 (shTy res))) (.bv rest.length)) z)
                    (.lam T s)))).1.ty = Gen.genDef.piX' ((Sh.nt :: rest).map shTy) (shTy res) := by
              simp only [Gen.genDef]; split <;> rfl
            refine ⟨.regular 1, ?_⟩
            rw [hv, hgt, tr_ty]
            simp only [RK.toG, List.tail_cons]
            exact List.mem_cons_self
          | _ => simp [loopHeadB] at hlh
      · rename_i hnl
        refine ⟨_, _, rfl, hL _ _, pd_key .., .regular 1, ?_⟩
        have hnl' : ∀ t c, b ≠ .lam t c := xsh_nonlam h.1
        have hls : Gen.loopShape val = none := by
          unfold Gen.loopShape
          rw [hval, lamTele_lamX' hnl']
          simp only
          split
          · rename_i R j z s heq
            have := Bridge.Check.spine_eq ((gspine_eq b).symm.trans heq)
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
theorem orig_rec {kf : Nat} {o : List (String × X × X)} (hprog : Gen.progOkB kf o = true) (hn : NamesOk o)
    (hsh : o.all shapeB = true) :
    ∀ e ∈ o, defIn (groupsOf kf o) (trName e.1) (tr (Gen.genDef e.1 e.2.1 e.2.2).1.ty)
      (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) = true := by
  intro e he
  have hent := (by simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1 e he :
    Gen.entryOkB (sigOf o) kf e = true)
  obtain ⟨n, ty, val⟩ := e
  obtain ⟨L, x, hdr, hL, hx, hint, hm⟩ := own_rec (sigOf o) kf n ty val hent (List.all_eq_true.mp hsh _ he)
  have hxs := own_survives hn he hdr hL hx
  unfold defIn
  refine List.any_eq_true.mpr ⟨x.toG, List.mem_map.mpr ⟨x, hxs, rfl⟩, List.any_eq_true.mpr ⟨_, hm, ?_⟩⟩
  simp

end Bridge.Close
