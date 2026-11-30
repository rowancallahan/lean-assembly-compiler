/- Bridge.Gen.AnnRen: the annotation checks survive `renameProg`. -/
import Bridge.Gen.Ann
import Bridge.Gen.RenProg

namespace Bridge.Gen.AnnRen
open ConLeche Bridge Bridge.Real
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Close (renX renN renDom renameProg)
open Bridge.Gen.Ann Bridge.Gen.RenProg

theorem renN_head {D : List String} {n s : String} (h : renN D n = s) (hs : s.toList.head? ≠ some 'n') :
    n = s := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
    exact hs this.symm
  · exact h

theorem renN_pc {D : List String} {n : String} (h : renN D n = "Prod.casesOn") : n = "Prod.casesOn" :=
  renN_head h (by decide)

theorem renN_ite {D : List String} {n : String} (h : renN D n = "ite") : n = "ite" :=
  renN_head h (by decide)

theorem renX_pc {D : List String} (f : X) {ls : List Nat} {A B Mo v : X}
    (h : renX D f = ((((X.c "Prod.casesOn" ls).app A).app B).app Mo).app v) :
    ∃ A0 B0 Mo0 v0, f = ((((X.c "Prod.casesOn" ls).app A0).app B0).app Mo0).app v0 := by
  rcases f with _ | _ | ⟨f1, v0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f1 with _ | _ | ⟨f2, Mo0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f2 with _ | _ | ⟨f3, B0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f3 with _ | _ | ⟨f4, A0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f4 with _ | _ | _ | _ | _ | _ | _ <;> simp [renX] at h
  rename_i n ls0
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [renN_pc h1]
  exact ⟨_, _, _, _, rfl⟩

theorem renX_ite {D : List String} (f : X) {ls : List Nat} {T c dd t : X}
    (h : renX D f = ((((X.c "ite" ls).app T).app c).app dd).app t) :
    ∃ T0 c0 dd0 t0, f = ((((X.c "ite" ls).app T0).app c0).app dd0).app t0 := by
  rcases f with _ | _ | ⟨f1, v0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f1 with _ | _ | ⟨f2, Mo0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f2 with _ | _ | ⟨f3, B0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f3 with _ | _ | ⟨f4, A0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f4 with _ | _ | _ | _ | _ | _ | _ <;> simp [renX] at h
  rename_i n ls0
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [renN_ite h1]
  exact ⟨_, _, _, _, rfl⟩


section ren
variable {D : List String} (hD : ∀ n ∈ D, reserved n = false) (hB : "instDecidableEqBool" ∉ D)
    {sig sig' : String → Option (List Sh × Sh)}
    (hsig : ∀ n p, sig n = some p → sig' (renN D n) = some p ∧ renN D n ∉ resNames)
    (hpr : ∀ n, VType.primSig n ≠ none → sig n = none → sig' n = none)
include hD hB hsig hpr

theorem annOk_ren_aux : ∀ (m : Nat) (x : X), sizeOf x < m → ∀ (k : Nat) (Γ : List Sh),
    annOk sig k Γ x = true → annOk sig' k Γ (renX D x) = true := by
  intro m
  induction m with
  | zero => intro x hx; omega
  | succ m ih =>
    intro x hx k Γ h
    rcases x with _ | _ | ⟨f, a⟩ | _ | _ | ⟨nd, t, v, b⟩ | _
    · simp [renX, annOk]
    · simp [renX, annOk]
    · -- app
      by_cases hP : ∃ (ls : List Nat) (A B Mo v T1 T2 body : X), f = ((((X.c "Prod.casesOn" ls).app A).app B).app Mo).app v ∧
          a = X.lam T1 (X.lam T2 body)
      · obtain ⟨ls, A, B, Mo, v, T1, T2, body, rfl, rfl⟩ := hP
        rw [annOk.eq_7] at h
        simp only [renX, renN_res hD (n := "Prod.casesOn") (by decide)]
        rw [annOk.eq_7]
        cases hv : xsh sig k Γ v with
        | none => rw [hv] at h; simp at h
        | some s =>
          cases s with
          | p l r =>
            rw [hv] at h
            rw [xsh_ren hD hB hsig hpr k Γ v _ hv]
            dsimp only at h ⊢
            cases hb : xsh sig k (r :: l :: Γ) body with
            | none => rw [hb] at h; simp at h
            | some sb =>
              rw [hb] at h
              rw [xsh_ren hD hB hsig hpr k _ body _ hb]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              obtain ⟨⟨⟨h1, hA, hB', hT1, hT2, hMo⟩, hv'⟩, hb'⟩ := h
              subst hA hB' hT1 hT2 hMo
              refine ⟨⟨⟨h1, ?_⟩, ih v (by simp at hx ⊢; omega) k Γ hv'⟩,
                ih body (by simp at hx ⊢; omega) k _ hb'⟩
              simp [renX, renX_shTy hD]
          | uw => rw [hv] at h; simp at h
          | nt => rw [hv] at h; simp at h
          | bf => rw [hv] at h; simp at h
          | ls => rw [hv] at h; simp at h
      · by_cases hI : ∃ (ls : List Nat) (T c dd t : X), f = ((((X.c "ite" ls).app T).app c).app dd).app t
        · obtain ⟨ls, T, c, dd, t, rfl⟩ := hI
          rw [annOk.eq_8] at h
          simp only [renX, renN_res hD (n := "ite") (by decide)]
          rw [annOk.eq_8]
          simp only [Bool.and_eq_true] at h ⊢
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          exact ⟨⟨ih c (by simp at hx ⊢; omega) k Γ h1, ih t (by simp at hx ⊢; omega) k Γ h2⟩,
            ih a (by simp at hx ⊢; omega) k Γ h3⟩
        · rw [annOk.eq_9 _ _ _ _ _ (fun ls A B Mo v T1 T2 body e1 e2 => hP ⟨ls, A, B, Mo, v, T1, T2, body, e1, e2⟩)
            (fun ls T c dd t e1 => hI ⟨ls, T, c, dd, t, e1⟩)] at h
          show annOk sig' k Γ (X.app (renX D f) (renX D a)) = true
          rw [annOk.eq_9]
          · simp only [Bool.and_eq_true] at h ⊢
            exact ⟨ih f (by simp at hx ⊢; omega) k Γ h.1, ih a (by simp at hx ⊢; omega) k Γ h.2⟩
          · intro ls A B Mo v T1 T2 body e1 e2
            obtain ⟨A0, B0, Mo0, v0, e⟩ := renX_pc f e1
            cases a <;> simp [renX] at e2
            rename_i T1' b'
            cases b' <;> simp [renX] at e2
            exact hP ⟨ls, A0, B0, Mo0, v0, _, _, _, e, rfl⟩
          · intro ls T c dd t e1
            obtain ⟨T0, c0, dd0, t0, e⟩ := renX_ite f e1
            exact hI ⟨ls, T0, c0, dd0, t0, e⟩
    · simp [renX, annOk]
    · simp [renX, annOk]
    · simp only [renX, annOk] at h ⊢
      cases hv : xsh sig k Γ v with
      | none => rw [hv] at h; simp at h
      | some sv =>
        rw [hv] at h
        rw [xsh_ren hD hB hsig hpr k Γ v _ hv]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine ⟨⟨?_, ih v (by simp at hx ⊢; omega) k Γ h2⟩, ih b (by simp at hx ⊢; omega) k _ h3⟩
        rw [h1, renX_shTy hD]
    · simp [renX, annOk]

theorem annOk_ren : ∀ (k : Nat) (Γ : List Sh) (x : X),
    annOk sig k Γ x = true → annOk sig' k Γ (renX D x) = true :=
  fun k Γ x h => annOk_ren_aux hD hB hsig hpr (sizeOf x + 1) x (Nat.lt_succ_self _) k Γ h

theorem bodyAnn_ren (kf : Nat) (ps : List Sh) (b : X) (h : bodyAnn sig kf ps b = true) :
    bodyAnn sig' kf ps (renX D b) = true := by
  unfold bodyAnn at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (annOk_ren hD hB hsig hpr _ _ _ h)
  · right
    split at h
    · rename_i ls Mo fi z T s
      simp only [Bool.and_eq_true] at h
      simp only [renX, renN_res hD (n := "Nat.casesOn") (by decide), Bool.and_eq_true]
      exact ⟨annOk_ren hD hB hsig hpr _ _ _ h.1, annOk_ren hD hB hsig hpr _ _ _ h.2⟩
    · cases h

theorem entryAnn_ren (kf : Nat) (e : String × X × X) (h : entryAnn sig kf e = true) :
    entryAnn sig' kf (renN D e.1, renX D e.2.1, renX D e.2.2) = true := by
  unfold entryAnn at h ⊢
  cases hs : sigTy e.2.1 with
  | none => rw [hs] at h; cases h
  | some q =>
    obtain ⟨ps, res⟩ := q
    rw [hs] at h
    simp only at h ⊢
    rw [sigTy_ren hD _ _ hs]
    simp only
    rw [Bridge.Close.strip_renX]
    cases hb : strip ps.length e.2.2 with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [Option.map_some] at h ⊢
      exact bodyAnn_ren hD hB hsig hpr _ _ _ h

end ren

section prog
variable {o : List (String × X × X)} (hres : ∀ e ∈ o, reserved e.1 = false)
include hres

theorem entryAnn_prog (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") {kf : Nat} {e : String × X × X}
    (h : entryAnn (sigOf o) kf e = true) :
    entryAnn (sigOf (renameProg o)) kf (renN (renDom o) e.1, renX (renDom o) e.2.1, renX (renDom o) e.2.2) = true :=
  entryAnn_ren (hD_of hres) (fun hm => by
      obtain ⟨e, he, h1⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
      exact hB e he h1) (fun n p hs => sigOf_ren hres hs) (fun n hp hs => prim_ren hres hp hs) kf e h

end prog

theorem emitXs_ann_ren {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ k, ∀ kf, k ≤ kf → ∀ e ∈ renameProg o, entryAnn (sigOf (renameProg o)) kf e = true := by
  obtain ⟨-, hres⟩ := ProgAll.emitXs_names h
  have hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool" := fun e he hn => by
    have := hres e he; rw [hn] at this; exact absurd this (by decide)
  obtain ⟨k, hk⟩ := emitXs_ann h
  refine ⟨k, fun kf hkf e he => ?_⟩
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact entryAnn_prog hres hB (hk kf hkf e0 he0)


end Bridge.Gen.AnnRen
