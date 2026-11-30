import Bridge.Gen.DefTab
import Bridge.Gen.IteThmsOk
import Bridge.GenScope
import Bridge.Gen.ThmOk

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases Bridge.GenR
open Bridge.Real.NanoDen (nm nm2)

section thms
variable {ph : List (Name × Head)}

theorem aux_scs {Δ : List Sh} {name : Name} {S : Sh} {rhs : Expr} (hsc : sc Δ.length rhs = true) :
    (auxThm name Δ S rhs).Ts.all (sc 0) = true ∧ sc 0 (auxThm name Δ S rhs).S = true ∧
    sc (auxThm name Δ S rhs).Ts.length (auxThm name Δ S rhs).lhs = true ∧
    sc (auxThm name Δ S rhs).Ts.length (auxThm name Δ S rhs).rhs = true := by
  refine ⟨?_, GenIte.sc_trS S, ?_, ?_⟩
  · simp only [auxThm, List.all_eq_true, List.mem_reverse, List.mem_map]
    rintro x ⟨s, _, rfl⟩; exact GenIte.sc_trS s
  · simp only [auxThm, List.length_reverse, List.length_map]
    rw [sc_apps_iff]
    exact ⟨rfl, fun a ha => sc_bvarsE _ a ha⟩
  · simpa [auxThm] using hsc

theorem thm_aux {name : Name} {Δ : List Sh} {S : Sh} {rhs : Expr} (hS : flatSh S = true)
    (hk : fragTab ph name = some ⟨[], (Δ.map trS).reverse, trS S⟩)
    (hsc : sc Δ.length rhs = true) (hr : Inf (fragTab ph) fragEqs (Δ.map trS) rhs (trS S)) :
    ThmE ph (auxThm name Δ S rhs) := by
  obtain ⟨h1, h2, h3, h4⟩ := aux_scs (name := name) (S := S) hsc
  refine thmOk_of h1 h2 h3 h4 ?_ ?_ ?_
  · show TyE _ _ ((Δ.map trS).reverse).reverse (trS S) (.sort AddOne.L1)
    rw [List.reverse_reverse]
    obtain ⟨T, h, hT⟩ := inf_trS (ph := ph) (Γ := Δ.map trS) S hS
    exact tyE_of h hT
  · show TyE _ _ ((Δ.map trS).reverse).reverse (Engine.apps (.const name []) (bvarsE Δ.length)) (trS S)
    rw [List.reverse_reverse]
    refine tyE_exact (inf_apps hk rfl ?_ ?_)
    · simpa using chk_envAll (tab := fragTab ph) (eqs := fragEqs) (Γ := Δ) (Ts := []) (as := []) (fun done => chk_nil) []
    · rw [inst_nil (GenIte.sc_trS S), substB_sc0 _ (GenIte.sc_trS S)]
  · show TyE _ _ ((Δ.map trS).reverse).reverse rhs (trS S)
    rw [List.reverse_reverse]
    exact tyE_exact hr


theorem sc_bvarsE2 : ∀ (n : Nat), ∀ a ∈ bvarsE2 n, sc (n + 2) a = true
  | 0, a, h => by simp [bvarsE2] at h
  | n + 1, a, h => by
    simp only [bvarsE2, List.mem_cons] at h
    rcases h with rfl | h
    · simp [sc]
    · exact GenNorm.sc_mono (by omega) (sc_bvarsE2 n a h)

theorem cases_scs {Γ : List Sh} {name : Name} {l r S : Sh} {rhs : Expr} (hsc : sc (Γ.length + 2) rhs = true) :
    (casesThm name Γ l r S rhs).Ts.all (sc 0) = true ∧ sc 0 (casesThm name Γ l r S rhs).S = true ∧
    sc (casesThm name Γ l r S rhs).Ts.length (casesThm name Γ l r S rhs).lhs = true ∧
    sc (casesThm name Γ l r S rhs).Ts.length (casesThm name Γ l r S rhs).rhs = true := by
  refine ⟨?_, GenIte.sc_trS S, ?_, ?_⟩
  · simp only [casesThm, List.all_eq_true, List.mem_reverse, List.mem_map]
    rintro x ⟨s, _, rfl⟩; exact GenIte.sc_trS s
  · simp only [casesThm, List.length_reverse, List.length_map, List.length_cons]
    rw [sc_apps_iff]
    refine ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact sc_bvarsE2 _ a ha
    · simp only [List.mem_singleton] at ha; subst ha
      have h1 := GenIte.sc_trS l
      have h2 := GenIte.sc_trS r
      simp only [pmkC, sc_apps_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨rfl, GenNorm.sc_mono (Nat.zero_le _) h1, GenNorm.sc_mono (Nat.zero_le _) h2, ?_, ?_⟩ <;> simp [sc]
  · simpa [casesThm] using hsc

section
variable {tab : Tab} {eqs : List (Expr × Expr)}

theorem chk_env2 {a b : Expr} {Γ : List Sh} {Ts as : List Expr}
    (hr : ∀ done, Chk tab eqs (a :: b :: Γ.map trS) [] [] Ts as done) :
    ∀ m, m ≤ Γ.length → ∀ done,
      Chk tab eqs (a :: b :: Γ.map trS) [] [] (((Γ.take m).map trS).reverse ++ Ts) (bvarsE2 m ++ as) done
  | 0, _, done => by simpa [bvarsE2] using hr done
  | m + 1, hm, done => by
    have hg : Γ[m]? = some Γ[m] := List.getElem?_eq_getElem (by omega)
    have e : ((Γ.take (m + 1)).map trS).reverse = trS Γ[m] :: ((Γ.take m).map trS).reverse := by
      rw [List.take_add_one, hg]; simp only [List.map_append, List.reverse_append, Option.toList_some, List.map_cons, List.map_nil]; rfl
    rw [e]
    simp only [bvarsE2, List.cons_append]
    exact chk_consB (Ta := trS Γ[m]) (inf_bvar (by simp [hg])) (by rw [closed_trS]; simp) (chk_env2 hr m (by omega) _)
end

set_option maxRecDepth 100000 in
theorem inf_pmk {Γ' : List Expr} {l r : Sh} (hl : flatSh l = true) (hr : flatSh r = true) :
    Inf (fragTab ph) fragEqs (trS r :: trS l :: Γ') (pmkC l r (.bvar 1) (.bvar 0)) (trS (.p l r)) := by
  obtain ⟨Ta, hTa, hTa'⟩ := inf_trS (ph := ph) (Γ := trS r :: trS l :: Γ') l hl
  obtain ⟨Tb, hTb, hTb'⟩ := inf_trS (ph := ph) (Γ := trS r :: trS l :: Γ') r hr
  unfold pmkC
  refine inf_apps (h := _) rfl rfl ?_ ?_
  · refine chk_consB hTa hTa' ?_
    refine chk_consB hTb hTb' ?_
    refine chk_consB (Ta := trS l) (inf_bvar (by simp)) ?_ ?_
    · have e : substB [trS r, trS l] (inst GenIte.prodMkHead.ps [Level.zero, Level.zero] (Expr.bvar 1)) = trS l := rfl
      rw [e]; simp
    refine chk_consB (Ta := trS r) (inf_bvar (by simp)) ?_ ?_
    · have e : substB [Expr.bvar 1, trS r, trS l] (inst GenIte.prodMkHead.ps [Level.zero, Level.zero] (Expr.bvar 1)) = trS r := rfl
      rw [e]; simp
    exact chk_nil
  · rw [GenIte.trS_p]; rfl

theorem thm_cases {name : Name} {Γ : List Sh} {l r S : Sh} {rhs : Expr} (hl : flatSh l = true) (hr : flatSh r = true)
    (hS : flatSh S = true)
    (hk : fragTab ph name = some ⟨[], (Γ.map trS).reverse ++ [trS (.p l r)], trS S⟩)
    (hsc : sc (Γ.length + 2) rhs = true)
    (hrhs : Inf (fragTab ph) fragEqs ((r :: l :: Γ).map trS) rhs (trS S)) :
    ThmE ph (casesThm name Γ l r S rhs) := by
  obtain ⟨h1, h2, h3, h4⟩ := cases_scs (name := name) (l := l) (r := r) (S := S) hsc
  refine thmOk_of h1 h2 h3 h4 ?_ ?_ ?_
  · show TyE _ _ (((r :: l :: Γ).map trS).reverse).reverse (trS S) (.sort AddOne.L1)
    rw [List.reverse_reverse]
    obtain ⟨T, h, hT⟩ := inf_trS (ph := ph) (Γ := (r :: l :: Γ).map trS) S hS
    exact tyE_of h hT
  · show TyE _ _ (((r :: l :: Γ).map trS).reverse).reverse
      (Engine.apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)])) (trS S)
    rw [List.reverse_reverse]
    refine tyE_exact (inf_apps hk rfl ?_ ?_)
    · have := chk_env2 (tab := fragTab ph) (eqs := fragEqs) (a := trS r) (b := trS l) (Γ := Γ)
        (Ts := [trS (.p l r)]) (as := [pmkC l r (.bvar 1) (.bvar 0)])
        (fun done => chk_consB (inf_pmk hl hr) (by rw [inst_nil (GenIte.sc_trS _), substB_sc0 _ (GenIte.sc_trS _)]; simp) chk_nil)
        Γ.length (Nat.le_refl _) []
      simpa using this
    · rw [inst_nil (GenIte.sc_trS S), substB_sc0 _ (GenIte.sc_trS S)]
  · show TyE _ _ (((r :: l :: Γ).map trS).reverse).reverse rhs (trS S)
    rw [List.reverse_reverse]
    exact tyE_exact hrhs

end thms

/-! ## the unconstrained corner: an `ite` node's decision term `dd` is not shape-checked, so it must carry no aux node -/

/-- no `let` / `ite` / `Prod.casesOn` anywhere: `auxEqs` is empty -/
def noAux : X → Bool
  | .app f a => noAux f && noAux a
  | .lt .. => false
  | .c n _ => n != "ite" && n != "Prod.casesOn"
  | _ => true

/-- at an `ite` node, the decision term has no aux node -/
def iteDdOk : X → Bool
  | .app (.app (.app (.app (.app (.c "ite" _) _) _) dd) _) _ => noAux dd
  | _ => true

/-- every `ite` node's decision term has no aux node -/
def ddOk : X → Bool
  | .app f a => iteDdOk (.app f a) && ddOk f && ddOk a
  | .lt _ t v b => ddOk t && ddOk v && ddOk b
  | .lam t b => ddOk t && ddOk b
  | .pi t b => ddOk t && ddOk b
  | _ => true

theorem auxEqs_noAux {sig : String → Option (List Sh × Sh)} {k : Nat} {d : Name} :
    ∀ (x : X), noAux x = true → ∀ (i : Nat) (Γ : List Sh), auxEqs sig k d i Γ x = []
  | .app f a, h, i, Γ => by
    simp only [noAux, Bool.and_eq_true] at h
    rw [auxEqs.eq_4 sig k d i Γ f a (fun ls A B Mo v T1 T2 body hf _ => by subst hf; simp [noAux] at h)
      (fun ls T c dd t hf => by subst hf; simp [noAux] at h),
      auxEqs_noAux f h.1, auxEqs_noAux a h.2]
    rfl
  | .bv _, _, i, Γ => auxEqs.eq_5 sig k d i Γ _ (by simp) (by simp) (by simp) (by simp)
  | .c _ _, _, i, Γ => auxEqs.eq_5 sig k d i Γ _ (by simp) (by simp) (by simp) (by simp)
  | .nat _, _, i, Γ => auxEqs.eq_5 sig k d i Γ _ (by simp) (by simp) (by simp) (by simp)
  | .lam _ _, _, i, Γ => auxEqs.eq_5 sig k d i Γ _ (by simp) (by simp) (by simp) (by simp)
  | .pi _ _, _, i, Γ => auxEqs.eq_5 sig k d i Γ _ (by simp) (by simp) (by simp) (by simp)
  | .lt .., h, _, _ => by simp [noAux] at h

theorem noAux_shTy : ∀ s : Sh, noAux (shTy s) = true
  | .uw | .nt | .ls | .bf => by decide
  | .p a b => by
    show noAux (ExprSpec.apps (.c "Prod" [0, 0]) [shTy a, shTy b]) = true
    simp [ExprSpec.apps, noAux, noAux_shTy a, noAux_shTy b]

theorem ddOk_apps : ∀ (as : List X) (g : X), ddOk (ExprSpec.apps g as) = true → ddOk g = true ∧ ∀ a ∈ as, ddOk a = true
  | [], g, h => ⟨h, by simp⟩
  | a :: as, g, h => by
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := ddOk_apps as (.app g a) h
    simp only [ddOk, Bool.and_eq_true] at h1
    refine ⟨h1.1.2, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.2
    · exact h2 b hb


/-! ## the spine bookkeeping -/

/-- the induction hypothesis at fuel `k` (any context) -/
def AuxRec (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf k : Nat) (d : Name) : Prop :=
  ∀ (p : Nat) (Γ' : List Sh) (y : X) (s' : Sh), (∀ g ∈ Γ', flatSh g = true) → xsh sig k Γ' y = some s' →
    noNC y = true → ddOk y = true → KTab sig ph kf d p Γ' y → ∀ t ∈ auxEqs sig kf d p Γ' y, ThmE ph t

/-- the claim for one argument -/
def ArgOk (sig : String → Option (List Sh × Sh)) (ph : List (Name × Head)) (kf : Nat) (d : Name) (Γ : List Sh) (a : X) : Prop :=
  ∀ p, noNC a = true → ddOk a = true → KTab sig ph kf d p Γ a → ∀ t ∈ auxEqs sig kf d p Γ a, ThmE ph t

theorem argOk_sh {sig ph kf k d Γ a s} (hΓ : ∀ g ∈ Γ, flatSh g = true) (rec : AuxRec sig ph kf k d)
    (h : xsh sig k Γ a = some s) : ArgOk sig ph kf d Γ a :=
  fun p h1 h2 h3 => rec p Γ a s hΓ h h1 h2 h3

theorem argOk_noAux {sig ph kf d Γ a} (h : noAux a = true) : ArgOk sig ph kf d Γ a :=
  fun p _ _ _ t ht => by rw [auxEqs_noAux a h] at ht; simp at ht

theorem aux_call {sig ph kf d Γ n ls as i} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (hnc : noNC (ExprSpec.apps (.c n ls) as) = true) (hdd : ddOk (ExprSpec.apps (.c n ls) as) = true)
    (ht : KTab sig ph kf d i Γ (ExprSpec.apps (.c n ls) as)) (hargs : ∀ a ∈ as, ArgOk sig ph kf d Γ a) :
    ∀ t ∈ auxEqs sig kf d i Γ (ExprSpec.apps (.c n ls) as), ThmE ph t := by
  intro t htm
  rcases auxEqs_spine hn as (.c n ls) rfl t htm with h | ⟨q, hq, h⟩
  · rw [auxEqs_noAux (.c n ls) (by simp [noAux, hn.1, hn.2])] at h; simp at h
  · have hmem : q.1 ∈ as := by rw [← spArgs_fst i as (.c n ls)]; exact List.mem_map_of_mem hq
    exact hargs q.1 hmem q.2 (noNC_arg hnc hmem) ((ddOk_apps as _ hdd).2 _ hmem) (KTab.arg hn rfl ht hq) t h

theorem mapM_mem {f : X → Option Sh} : ∀ (as : List X) (ps : List Sh), as.mapM f = some ps → ∀ a ∈ as, ∃ s, f a = some s
  | [], _, _, a, ha => by simp at ha
  | b :: as, ps, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hb : f b with
    | none => simp [hb] at h
    | some p =>
      cases hs : as.mapM f with
      | none => simp [hb, hs] at h
      | some qs =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨p, hb⟩
        · exact mapM_mem as qs hs a ha


theorem ddOk_ite {ls : List Nat} {T c dd t f : X}
    (h : ddOk (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) = true) :
    noAux dd = true ∧ ddOk c = true ∧ ddOk t = true ∧ ddOk f = true := by
  simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil, ddOk, iteDdOk, Bool.and_eq_true, true_and, and_true] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all

theorem aux_iteCond {sig ph kf k d Γ c dd} (hΓ : ∀ g ∈ Γ, flatSh g = true) (rec : AuxRec sig ph kf k d)
    (hic : iteCond (xsh sig k Γ) c dd = true) : ∀ i, KTab sig ph kf d i Γ c → noNC c = true → ddOk c = true →
      ∀ t ∈ auxEqs sig kf d i Γ c, ThmE ph t := by
  intro i ht hnc hdd
  have hu : ∀ n : String, n ≠ "Prod.casesOn" ∧ n ≠ "ite" → True := fun _ _ => trivial
  unfold iteCond at hic
  split at hic
  · rename_i ls' T' I A B hsp
    simp only [decide_eq_true_eq] at hic
    have hc : c = ExprSpec.apps (.c "LT.lt" ls') [T', I, A, B] := by rw [← GenIte.apps_spine c, hsp]
    subst hc
    have hn : "LT.lt" ≠ "Prod.casesOn" ∧ "LT.lt" ≠ "ite" := by decide
    refine aux_call hn hnc hdd ht ?_
    rcases hic with ⟨rfl, rfl, rfl, hd, hA, hB⟩ | ⟨rfl, rfl, rfl, hd, hA, hB⟩ <;>
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact argOk_noAux (by simp [noAux, U])
      · exact argOk_noAux (by simp [noAux])
      · exact argOk_sh hΓ rec hA
      · exact argOk_sh hΓ rec hB
  · rename_i ls' Bo q tt hsp
    split at hic
    · rename_i ls2 T2 I A B hsq
      simp only [decide_eq_true_eq] at hic
      obtain ⟨rfl, rfl, rfl, rfl, hd, hc⟩ := hic
      have hc' : c = ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], q, .c "Bool.true" []] := by
        rw [← GenIte.apps_spine c, hsp]
      have hq : q = ExprSpec.apps (.c "BEq.beq" [0]) [T2, I, A, B] := by rw [← GenIte.apps_spine q, hsq]
      subst hc'
      have hn : "Eq" ≠ "Prod.casesOn" ∧ "Eq" ≠ "ite" := by decide
      refine aux_call hn hnc hdd ht ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact argOk_noAux (by simp [noAux])
      · intro p hnq hdq htq
        subst hq
        have hn2 : "BEq.beq" ≠ "Prod.casesOn" ∧ "BEq.beq" ≠ "ite" := by decide
        refine aux_call hn2 hnq hdq htq ?_
        rcases hc with ⟨rfl, rfl, hA, hB⟩ | ⟨rfl, rfl, hA, hB⟩ <;>
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact argOk_noAux (by simp [noAux, U])
          · exact argOk_noAux (by simp [noAux, ExprSpec.apps, U])
          · exact argOk_sh hΓ rec hA
          · exact argOk_sh hΓ rec hB
      · exact argOk_noAux (by simp [noAux])
    · cases hic
  · cases hic


theorem binInst_names {n i j : String} (h : binInst n = some (i, j)) :
    i ≠ "ite" ∧ i ≠ "Prod.casesOn" ∧ j ≠ "ite" ∧ j ≠ "Prod.casesOn" := by
  unfold binInst at h
  split at h <;> first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; decide) | (cases h)

set_option maxHeartbeats 1000000 in
theorem aux_app {sig ph kf} {k : Nat} {d : Name} {i : Nat} {Γ : List Sh} {e : X} {s : Sh} (hk : k ≤ kf)
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hΓ : ∀ g ∈ Γ, flatSh g = true) (rec : AuxRec sig ph kf k d)
    (hx : xshApp sig (xsh sig k) Γ e = some s) (hnc : noNC e = true) (hdd : ddOk e = true)
    (ht : KTab sig ph kf d i Γ e) : ∀ t ∈ auxEqs sig kf d i Γ e, ThmE ph t := by
  have he := GenIte.apps_spine e
  unfold xshApp at hx
  generalize hsp : ExprSpec.spine e = sp at hx he
  split at hx
  case h_1 ls kk i' =>
    subst he; split at hx
    · rename_i hc; obtain ⟨rfl, rfl, hkk⟩ := hc
      exact aux_call (by decide) hnc hdd ht (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact argOk_noAux (by simp [noAux]))
    · cases hx
  case h_2 ls kk i' =>
    subst he; split at hx
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      exact aux_call (by decide) hnc hdd ht (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact argOk_noAux (by simp [noAux]))
    · cases hx
  case h_4 ls A B a b =>
    subst he
    have hn : "Prod.mk" ≠ "Prod.casesOn" ∧ "Prod.mk" ≠ "ite" := by decide
    split at hx
    · rename_i sa sb ha hb
      split at hx
      · rename_i hc; obtain ⟨rfl, rfl, rfl, hfa, hfb⟩ := hc; cases hx
        refine aux_call hn hnc hdd ht ?_
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact argOk_noAux (noAux_shTy _)
        · exact argOk_noAux (noAux_shTy _)
        · exact argOk_sh hΓ rec ha
        · exact argOk_sh hΓ rec hb
      · cases hx
    · cases hx
  case h_5 ls A B Mo v T1 T2 body =>
    subst he
    split at hx
    · rename_i l r hv
      split at hx
      · rename_i hc
        have hv' := xsh_le hv hk
        have hb' := xsh_le hx hk
        have hncs : ∀ a ∈ [A, B, Mo, v, X.lam T1 (X.lam T2 body)], noNC a = true := fun a ha => noNC_arg' hnc ha
        have hdds := (ddOk_apps _ _ hdd).2
        have hncv : noNC v = true := hncs v (by simp)
        have hncb : noNC body = true := (by simpa [noNC] using hncs (X.lam T1 (X.lam T2 body)) (by simp) : _ ∧ _ ∧ _).2.2
        have hddv : ddOk v = true := hdds v (by simp)
        have hddb : ddOk body = true := (by simpa [ddOk] using hdds (X.lam T1 (X.lam T2 body)) (by simp) : _ ∧ _ ∧ _).2.2
        have hpl : flatSh (Sh.p l r) = true := xsh_flat hsig hΓ hncv hv
        have hfl : flatSh l = true ∧ flatSh r = true := by simpa [flatSh] using hpl
        have hΓ' : ∀ g ∈ r :: l :: Γ, flatSh g = true := by
          intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | rfl | hg
          · exact hfl.2
          · exact hfl.1
          · exact hΓ g hg
        have hfs : flatSh s = true := xsh_flat hsig hΓ' hncb hx
        have hmem : casesThm (kname d i) Γ l r s
            (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body) ∈
            auxEqs sig kf d i Γ (ExprSpec.apps (.c "Prod.casesOn" ls) [A, B, Mo, v, .lam T1 (.lam T2 body)]) := by
          simp [ExprSpec.apps, auxEqs, hv', hb']
        intro t htm
        have htm' := htm
        simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil, auxEqs, hv', hb', List.mem_append, List.mem_cons] at htm'
        rcases htm' with h | rfl | h
        · exact rec _ Γ v _ hΓ hv hncv hddv (ht.sub fun t' h' => by simp [ExprSpec.apps, auxEqs, h']) t h
        · refine thm_cases hfl.1 hfl.2 hfs (ht _ hmem _ _ (auxHead_casesThm (auxName_kname _ _) _ _ _ _ _)) ?_ ?_
          · simpa using sc_N sig ⟨hres.2, hres.1⟩ k d _ (r :: l :: Γ) body s hx hncb
          · exact inferN hdef hres k d _ (r :: l :: Γ) body s hk hx hncb
              (ht.sub fun t' h' => by simp [ExprSpec.apps, auxEqs, hv', hb', h'])
        · exact rec _ (r :: l :: Γ) body s hΓ' hx hncb hddb
            (ht.sub fun t' h' => by simp [ExprSpec.apps, auxEqs, hv', hb', h']) t h
      · cases hx
    · cases hx
  case h_6 => subst he; simp [ExprSpec.apps, noNC, outside] at hnc
  case h_7 ls T =>
    subst he; split at hx
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      exact aux_call (by decide) hnc hdd ht (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl <;> exact argOk_noAux (by simp [noAux]))
    · cases hx
  case h_9 => cases hx
  case h_8 n ls as _ _ _ _ _ _ _ =>
    subst he
    cases hbi : binInst n with
    | some q =>
      obtain ⟨i1, j1⟩ := q
      rw [hbi] at hx; dsimp only at hx
      have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
        constructor <;> (rintro rfl; simp [binInst] at hbi)
      have hij := binInst_names hbi
      split at hx
      · rename_i t1 t2 t3 ins a b
        split at hx
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, ha, hb⟩ := hc
          cases hx
          refine aux_call hn hnc hdd ht ?_
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact argOk_noAux (by simp [noAux, U])
          · exact argOk_noAux (by simp [noAux, U])
          · exact argOk_noAux (by simp [noAux, U])
          · exact argOk_noAux (by simp [noAux, U, ExprSpec.apps, hij])
          · exact argOk_sh hΓ rec ha
          · exact argOk_sh hΓ rec hb
        · cases hx
      · cases hx
    | none =>
      rw [hbi] at hx; dsimp only at hx
      split at hx
      · rename_i hls
        subst hls
        cases hs : sig n with
        | some q =>
          obtain ⟨ps, res⟩ := q
          rw [hs] at hx; dsimp only at hx
          split at hx
          · rename_i hm
            have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
              constructor <;> (rintro rfl; simp [hres] at hs)
            refine aux_call hn hnc hdd ht ?_
            intro x hx
            obtain ⟨s', hs'⟩ := mapM_mem _ _ hm x hx
            exact argOk_sh hΓ rec hs'
          · cases hx
        | none =>
          rw [hs] at hx; dsimp only at hx
          cases hp : VType.primSig n with
          | some q =>
            obtain ⟨ps, res⟩ := q
            rw [hp] at hx; dsimp only at hx
            split at hx
            · rename_i hm
              have hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite" := by
                have := VType.primSig_names hp
                constructor <;> (rintro rfl; simp at this)
              refine aux_call hn hnc hdd ht ?_
              intro x hx
              obtain ⟨s', hs'⟩ := mapM_mem _ _ hm x hx
              exact argOk_sh hΓ rec hs'
            · cases hx
          | none => rw [hp] at hx; cases hx
      · cases hx
  case h_3 ls T c dd t f =>
    subst he
    split at hx
    · rename_i a b ha hb
      split at hx
      · rename_i hc
        obtain ⟨hab, hls, hT, hfl, hic⟩ := hc
        subst hab
        cases hx
        have hncs : ∀ x ∈ [T, c, dd, t, f], noNC x = true := fun x hx => noNC_arg' hnc hx
        have hdc := ddOk_ite hdd
        have hncc : noNC c = true := hncs c (by simp)
        have hnct : noNC t = true := hncs t (by simp)
        have hncf : noNC f = true := hncs f (by simp)
        have ha' := xsh_le ha hk
        intro t' htm
        have htm' := htm
        simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil, auxEqs, ha', List.mem_append, List.mem_cons] at htm'
        have hmT : auxThm (kbname d i true) Γ s (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t) ∈
            auxEqs sig kf d i Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) := by simp [ExprSpec.apps, auxEqs, ha']
        have hmF : auxThm (kbname d i false) Γ s (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f) ∈
            auxEqs sig kf d i Γ (ExprSpec.apps (.c "ite" ls) [T, c, dd, t, f]) := by simp [ExprSpec.apps, auxEqs, ha']
        have hdds : ∀ x ∈ [T, c, dd, t, f], ddOk x = true := fun x hx => (ddOk_apps _ _ hdd).2 x hx
        have htt : KTab sig ph kf d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t :=
          ht.sub fun t'' h' => by simp [ExprSpec.apps, auxEqs, ha', h']
        have htf : KTab sig ph kf d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f :=
          ht.sub fun t'' h' => by simp [ExprSpec.apps, auxEqs, ha', h']
        rcases htm' with (h | h) | rfl | rfl | (h | h) | h
        · exact aux_iteCond hΓ rec hic _ (ht.sub fun t'' h' => by simp [ExprSpec.apps, auxEqs, h']) hncc
            (hdds c (by simp)) t' h
        · rw [auxEqs_noAux dd hdc.1] at h; simp at h
        · exact thm_aux hfl (ht _ hmT _ _ (auxHead_auxThm (auxName_kbname _ _ _) _ _ _))
            (by simpa using sc_N sig ⟨hres.2, hres.1⟩ k d _ Γ t s ha hnct)
            (inferN hdef hres k d _ Γ t s hk ha hnct htt)
        · exact thm_aux hfl (ht _ hmF _ _ (auxHead_auxThm (auxName_kbname _ _ _) _ _ _))
            (by simpa using sc_N sig ⟨hres.2, hres.1⟩ k d _ Γ f s hb hncf)
            (inferN hdef hres k d _ Γ f s hk hb hncf htf)
        · exact iteThms_ok hfl t' h
        · exact rec _ Γ t s hΓ ha hnct hdc.2.2.1 htt t' h
        · exact rec _ Γ f s hΓ hb hncf hdc.2.2.2 htf t' h
      · cases hx
    · cases hx


/-- every aux equation reachable in a checked term passes `Thm.ok`, by induction on `xsh`'s fuel -/
theorem auxOk {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat} (d : Name)
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig) :
    ∀ (k : Nat), k ≤ kf → AuxRec sig ph kf k d
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [xsh] at h
  | k + 1, hk, p, Γ, .bv j, s, _, h, _, _, _ => by
    intro t ht; rw [auxEqs_noAux (.bv j) rfl] at ht; simp at ht
  | k + 1, hk, p, Γ, .lt nd tt v b, s, hΓ, h, hnc, hdd, ht => by
    simp only [xsh] at h
    split at h
    · rename_i sv hv
      split at h
      · have hncv : noNC v = true := by simp [noNC] at hnc; exact hnc.1.2
        have hncb : noNC b = true := by simp [noNC] at hnc; exact hnc.2
        have hddv : ddOk v = true := by simp [ddOk] at hdd; exact hdd.1.2
        have hddb : ddOk b = true := by simp [ddOk] at hdd; exact hdd.2
        have hfv : flatSh sv = true := xsh_flat hsig hΓ hncv hv
        have hΓ' : ∀ g ∈ sv :: Γ, flatSh g = true := by
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hfv
          · exact hΓ g hg
        have hfs : flatSh s = true := xsh_flat hsig hΓ' hncb h
        have hv' := xsh_le hv (by omega : k ≤ kf)
        have hb' := xsh_le h (by omega : k ≤ kf)
        have hmem : auxThm (kname d p) (sv :: Γ) s (N d (p + 1 + size tt + size v) (sv :: Γ) b) ∈
            auxEqs sig kf d p Γ (.lt nd tt v b) := by simp [auxEqs, hv', hb']
        have htb : KTab sig ph kf d (p + 1 + size tt + size v) (sv :: Γ) b :=
          ht.sub fun t' h' => by simp [auxEqs, hv', hb', h']
        intro t' htm
        have htm' := htm
        simp only [auxEqs, hv', hb', List.mem_append, List.mem_cons] at htm'
        rcases htm' with h1 | rfl | h1
        · exact auxOk d hdef hres hsig k (by omega) _ Γ v sv hΓ hv hncv hddv
            (ht.sub fun t'' h'' => by simp [auxEqs, h'']) t' h1
        · exact thm_aux hfs (ht _ hmem _ _ (auxHead_auxThm (auxName_kname _ _) _ _ _))
            (by simpa using sc_N sig ⟨hres.2, hres.1⟩ k d _ (sv :: Γ) b s h hncb)
            (inferN hdef hres k d _ (sv :: Γ) b s (by omega) h hncb htb)
        · exact auxOk d hdef hres hsig k (by omega) _ (sv :: Γ) b s hΓ' h hncb hddb htb t' h1
      · cases h
    · cases h
  | k + 1, hk, p, Γ, .c n ls, s, hΓ, h, hnc, hdd, ht =>
    aux_app (k := k) (by omega) hdef hres hsig hΓ (auxOk d hdef hres hsig k (by omega)) (by simpa [xsh] using h) hnc hdd ht
  | k + 1, hk, p, Γ, .app f a, s, hΓ, h, hnc, hdd, ht =>
    aux_app (k := k) (by omega) hdef hres hsig hΓ (auxOk d hdef hres hsig k (by omega)) (by simpa [xsh] using h) hnc hdd ht
  | _ + 1, _, _, _, .lam _ _, _, _, h, _, _, _ | _ + 1, _, _, _, .pi _ _, _, _, h, _, _, _
  | _ + 1, _, _, _, .nat _, _, _, h, _, _, _ => by simp [xsh] at h

/-- **the aux equations of a checked emitted term pass `Thm.ok` against the program table** (at every large fuel).
`ddOk x` (every `ite` node's decision term carries no `let` / `ite` / `Prod.casesOn`, as the emitter produces them)
is needed: `xsh` does not look inside the decision term, whose `auxEqs` would otherwise be unconstrained. -/
theorem auxEqs_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (d : Name) : ∀ (i : Nat) (Γ : List Sh) (x : X) (s : Sh), (∀ g ∈ Γ, flatSh g = true) →
      xsh sig kf Γ x = some s → noNC x = true → ddOk x = true → KTab sig ph kf d i Γ x →
      ∀ t ∈ auxEqs sig kf d i Γ x, ThmE ph t :=
  fun i Γ x s hΓ h hnc hdd ht => auxOk d hdef hres hsig kf (Nat.le_refl _) i Γ x s hΓ h hnc hdd ht

end Bridge.Gen.InferN
