/- Bridge.Close.AtOk: `AT` holds of every term that has a shape (`xsh`). -/
import Bridge.Close.FullPdIt
import Bridge.Close.NokComplete

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoTiny (apps_c_inj)

theorem AT_inert (sig : String → Option (List Sh × Sh)) (kf : Nat) (Γ : List Sh) :
    ∀ x : X, NokC.inert x = true → AT sig kf Γ x
  | .bv _, _ => by simp [AT]
  | .c _ _, _ => by simp [AT]
  | .nat _, _ => by simp [AT]
  | .lam _ _, _ => by simp [AT]
  | .pi _ _, _ => by simp [AT]
  | .lt .., h => by simp [NokC.inert] at h
  | .app f a, h => by
    simp only [NokC.inert, Bool.and_eq_true] at h
    have h1 := AT_inert sig kf Γ f h.1
    have h2 := AT_inert sig kf Γ a h.2
    rw [AT.eq_4 _ _ _ _ _ (fun ls A B Mo v T1 T2 body hf _ => by subst hf; simp [NokC.inert] at h)
      (fun ls T c dd t hf => by subst hf; simp [NokC.inert] at h)]
    exact ⟨h1, h2⟩

theorem AT_app_c (sig : String → Option (List Sh × Sh)) (kf : Nat) (Γ : List Sh) {n : String} (ls : List Nat)
    (h1 : n ≠ "Prod.casesOn") (h2 : n ≠ "ite") (ys : List X) (a : X) :
    AT sig kf Γ (.app (ExprSpec.apps (.c n ls) ys) a) = (AT sig kf Γ (ExprSpec.apps (.c n ls) ys) ∧ AT sig kf Γ a) := by
  refine AT.eq_4 _ _ _ _ _ (fun ls' A B Mo v T1 T2 body hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · have : ExprSpec.apps (.c n ls) ys = ExprSpec.apps (.c "Prod.casesOn" ls') [A, B, Mo, v] := by
      rw [hf]; rfl
    exact h1 (apps_c_inj this).1
  · have : ExprSpec.apps (.c n ls) ys = ExprSpec.apps (.c "ite" ls') [T, c, dd, t] := by
      rw [hf]; rfl
    exact h2 (apps_c_inj this).1

theorem AT_apps (sig : String → Option (List Sh × Sh)) (kf : Nat) (Γ : List Sh) {n : String} (ls : List Nat)
    (h1 : n ≠ "Prod.casesOn") (h2 : n ≠ "ite") :
    ∀ xs : List X, (∀ x ∈ xs, AT sig kf Γ x) → AT sig kf Γ (ExprSpec.apps (.c n ls) xs) := by
  suffices H : ∀ m, ∀ xs : List X, xs.length = m → (∀ x ∈ xs, AT sig kf Γ x) →
      AT sig kf Γ (ExprSpec.apps (.c n ls) xs) from fun xs => H _ xs rfl
  intro m
  induction m with
  | zero =>
    intro xs hn
    obtain rfl := List.length_eq_zero_iff.mp hn
    intro _; simp [ExprSpec.apps, AT]
  | succ m ih =>
    intro xs hn h
    obtain ⟨ys, y, rfl⟩ : ∃ ys y, xs = ys ++ [y] := by
      rcases List.eq_nil_or_concat xs with h | ⟨L, b, h⟩
      · subst h; simp at hn
      · exact ⟨L, b, by simpa using h⟩
    have e : ExprSpec.apps (.c n ls) (ys ++ [y]) = .app (ExprSpec.apps (.c n ls) ys) y := by
      simp [ExprSpec.apps, List.foldl_append]
    rw [e, AT_app_c sig kf Γ ls h1 h2]
    exact ⟨ih ys (by simpa using hn) fun x hx => h x (List.mem_append_left _ hx), h y (by simp)⟩


theorem iteCond_AT (sig : String → Option (List Sh × Sh)) (kf : Nat) (Γ : List Sh) {r : X → Option Sh}
    (hr : ∀ a s, r a = some s → GenR.noNC a = true → AT sig kf Γ a) {c d : X} (h : iteCond r c d = true)
    (hnc : GenR.noNC c = true) : AT sig kf Γ c := by
  have he := GenIte.apps_spine c
  unfold iteCond at h
  generalize hsp : ExprSpec.spine c = sp at h he
  split at h
  · rename_i ls T I a b
    dsimp only at he; subst he
    simp only [decide_eq_true_eq] at h
    refine AT_apps sig kf Γ _ (by decide) (by decide) _ ?_
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases h with ⟨-, rfl, rfl, -, ha, hb⟩ | ⟨-, rfl, rfl, -, ha, hb⟩ <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
    first
      | exact AT_inert sig kf Γ _ (by simp [NokC.inert, U])
      | exact hr _ _ ha (Bridge.Gen.InferN.noNC_arg hnc (by simp))
      | exact hr _ _ hb (Bridge.Gen.InferN.noNC_arg hnc (by simp))
  · rename_i ls Bo q tt
    dsimp only at he; subst he
    split at h
    · rename_i ls' T I a b hsq
      have hq : q = ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b] := by rw [← GenIte.apps_spine q, hsq]
      subst hq
      have hncq : GenR.noNC (ExprSpec.apps (.c "BEq.beq" ls') [T, I, a, b]) = true :=
        Bridge.Gen.InferN.noNC_arg hnc (by simp)
      simp only [decide_eq_true_eq] at h
      obtain ⟨-, rfl, rfl, -, -, h5⟩ := h
      refine AT_apps sig kf Γ _ (by decide) (by decide) _ ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact AT_inert sig kf Γ _ (by simp [NokC.inert])
      · refine AT_apps sig kf Γ _ (by decide) (by decide) _ ?_
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases h5 with ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha, hb⟩ <;>
        rcases hx with rfl | rfl | rfl | rfl <;>
        first
          | exact AT_inert sig kf Γ _ (by simp [NokC.inert, U, ExprSpec.apps, ExprSpec.beqInstU])
          | exact hr _ _ ha (Bridge.Gen.InferN.noNC_arg hncq (by simp))
          | exact hr _ _ hb (Bridge.Gen.InferN.noNC_arg hncq (by simp))
      · exact AT_inert sig kf Γ _ (by simp [NokC.inert])
    · cases h
  · cases h


theorem mapM_some' {f : X → Option Sh} : ∀ {as : List X} {ps : List Sh}, as.mapM f = some ps →
    ∀ a ∈ as, ∃ s, f a = some s := NokC.mapM_some

theorem AT_app_case {sig : String → Option (List Sh × Sh)} (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none)
    {kf k : Nat} (hk : k + 1 ≤ kf) {Γ : List Sh} {e : X} {s : Sh}
    (rec : ∀ (Γ : List Sh) (y : X) (s' : Sh), xsh sig k Γ y = some s' → GenR.noNC y = true → AT sig kf Γ y)
    (hxs : xshApp sig (xsh sig k) Γ e = some s) (hnc : GenR.noNC e = true) : AT sig kf Γ e := by
  have he := GenIte.apps_spine e
  unfold xshApp at hxs
  generalize hsp : ExprSpec.spine e = sp at hxs he
  split at hxs
  case h_1 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl, -⟩ := hc
      exact AT_inert sig kf Γ _ (by simp [NokC.inert, ExprSpec.apps])
    · cases hxs
  case h_2 ls kk i' =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      exact AT_inert sig kf Γ _ (by simp [NokC.inert, ExprSpec.apps])
    · cases hxs
  case h_4 ls A B a b =>
    subst he
    split at hxs
    · rename_i sa sb ha' hb'
      split at hxs
      · rename_i hc; obtain ⟨rfl, rfl, rfl, -, -⟩ := hc
        refine AT_apps sig kf Γ _ (by decide) (by decide) _ ?_
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact AT_inert sig kf Γ _ (NokC.inert_shTy _)
        · exact AT_inert sig kf Γ _ (NokC.inert_shTy _)
        · exact rec _ _ _ ha' (Bridge.Gen.InferN.noNC_arg hnc (by simp))
        · exact rec _ _ _ hb' (Bridge.Gen.InferN.noNC_arg hnc (by simp))
      · cases hxs
    · cases hxs
  case h_5 ls A B Mo v T1 T2 body =>
    subst he
    split at hxs
    · rename_i l r hv
      split at hxs
      · rename_i hc
        have hv' := Gen.XshOk.xsh_le hv kf (by omega)
        have hb' := Gen.XshOk.xsh_le hxs kf (by omega)
        have hncv : GenR.noNC v = true := by simp [ExprSpec.apps, GenR.noNC] at hnc; simp [hnc]
        have hncb : GenR.noNC body = true := by simp [ExprSpec.apps, GenR.noNC] at hnc; simp [hnc]
        show AT sig kf Γ (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)))
        rw [AT.eq_2]
        simp only [hv', hb', Option.isSome_some, true_and]
        exact ⟨rec _ _ _ hv hncv, rec _ _ _ hxs hncb⟩
      · cases hxs
    · cases hxs
  case h_6 => subst he; simp [ExprSpec.apps, GenR.noNC, GenR.outside] at hnc
  case h_7 ls T =>
    subst he; split at hxs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      exact AT_inert sig kf Γ _ (by simp [NokC.inert, ExprSpec.apps])
    · cases hxs
  case h_9 => cases hxs
  case h_8 n ls as _ _ _ _ _ _ _ =>
    subst he
    cases hbi : binInst n with
    | some q =>
      obtain ⟨i1, j1⟩ := q
      rw [hbi] at hxs; dsimp only at hxs
      have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
        constructor <;> (rintro rfl; simp [binInst] at hbi)
      split at hxs
      · rename_i t1 t2 t3 ins a b
        split at hxs
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, ha', hb'⟩ := hc
          refine AT_apps sig kf Γ _ hn.1 hn.2 _ ?_
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact AT_inert sig kf Γ _ (by simp [NokC.inert, U])
          · exact AT_inert sig kf Γ _ (by simp [NokC.inert, U])
          · exact AT_inert sig kf Γ _ (by simp [NokC.inert, U])
          · exact AT_inert sig kf Γ _ (NokC.binInst_inert hbi)
          · exact rec _ _ _ ha' (Bridge.Gen.InferN.noNC_arg hnc (by simp))
          · exact rec _ _ _ hb' (Bridge.Gen.InferN.noNC_arg hnc (by simp))
        · cases hxs
      · cases hxs
    | none =>
      rw [hbi] at hxs; dsimp only at hxs
      split at hxs
      · rename_i hls
        subst hls
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hxs; dsimp only at hxs
          split at hxs
          · rename_i hm
            have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
              constructor <;> (rintro rfl; simp [hres] at hs)
            refine AT_apps sig kf Γ _ hn.1 hn.2 _ fun x hx => ?_
            obtain ⟨s', hs'⟩ := NokC.mapM_some hm x hx
            exact rec _ _ _ hs' (Bridge.Gen.InferN.noNC_arg hnc hx)
          · cases hxs
        | none =>
          rw [hs] at hxs; dsimp only at hxs
          cases hp : VType.primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            rw [hp] at hxs; dsimp only at hxs
            split at hxs
            · rename_i hm
              have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
                have := VType.primSig_names hp
                constructor <;> (rintro rfl; simp at this)
              refine AT_apps sig kf Γ _ hn.1 hn.2 _ fun x hx => ?_
              obtain ⟨s', hs'⟩ := NokC.mapM_some hm x hx
              exact rec _ _ _ hs' (Bridge.Gen.InferN.noNC_arg hnc hx)
            · cases hxs
          | none => rw [hp] at hxs; cases hxs
      · cases hxs
  case h_3 ls T c dd t f =>
    subst he
    split at hxs
    · rename_i a b hta hfa
      split at hxs
      · rename_i hc
        obtain ⟨hab, hls, hT, hfl, hic⟩ := hc
        have hta' := Gen.XshOk.xsh_le hta kf (by omega)
        have hncc : GenR.noNC c = true := Bridge.Gen.InferN.noNC_arg hnc (by simp)
        have hnct : GenR.noNC t = true := Bridge.Gen.InferN.noNC_arg hnc (by simp)
        have hncf : GenR.noNC f = true := Bridge.Gen.InferN.noNC_arg hnc (by simp)
        show AT sig kf Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f)
        rw [AT.eq_3]
        simp only [hta', Option.isSome_some, true_and]
        refine ⟨iteCond_AT sig kf Γ (r := xsh sig k Γ) (fun a s h hn => rec _ _ _ h hn) hic hncc, rec _ _ _ hta hnct, rec _ _ _ hfa hncf⟩
      · cases hxs
    · cases hxs


theorem AT_of_xsh {sig : String → Option (List Sh × Sh)} (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) :
    ∀ (k : Nat) (Γ : List Sh) (x : X) (s : Sh), xsh sig k Γ x = some s → GenR.noNC x = true →
      ∀ kf, k ≤ kf → AT sig kf Γ x
  | 0, _, _, _, h, _, _, _ => by simp [xsh] at h
  | k + 1, Γ, .bv j, s, _, _, _, _ => by simp [AT]
  | k + 1, Γ, .lt nd t v b, s, h, hnc, kf, hk => by
    simp only [xsh] at h
    split at h
    · rename_i sv hv
      split at h
      · have hncv : GenR.noNC v = true := by simp [GenR.noNC] at hnc; simp [hnc]
        have hncb : GenR.noNC b = true := by simp [GenR.noNC] at hnc; simp [hnc]
        have hv' := Gen.XshOk.xsh_le hv kf (by omega)
        have hb' := Gen.XshOk.xsh_le h kf (by omega)
        rw [AT.eq_1]
        simp only [hv', hb', Option.isSome_some, true_and]
        exact ⟨AT_of_xsh hres k Γ v sv hv hncv kf (by omega), AT_of_xsh hres k (sv :: Γ) b s h hncb kf (by omega)⟩
      · cases h
    · cases h
  | k + 1, Γ, .c n ls, s, h, hnc, kf, hk =>
    AT_app_case hres hk (fun Γ' y s' h1 h2 => AT_of_xsh hres k Γ' y s' h1 h2 kf (by omega)) h hnc
  | k + 1, Γ, .app f a, s, h, hnc, kf, hk =>
    AT_app_case hres hk (fun Γ' y s' h1 h2 => AT_of_xsh hres k Γ' y s' h1 h2 kf (by omega)) h hnc
  | _ + 1, _, .lam _ _, _, h, _, _, _ | _ + 1, _, .pi _ _, _, h, _, _, _
  | _ + 1, _, .nat _, _, h, _, _, _ => by simp [xsh] at h

end Bridge.Close
