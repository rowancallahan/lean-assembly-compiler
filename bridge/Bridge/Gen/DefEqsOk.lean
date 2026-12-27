import Bridge.Gen.DefTab
import Bridge.GenScope
import Bridge.Gen.ThmOk
import Bridge.Gen.InferSubst

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases Bridge.GenR

/-! ## scoping of the table and the type equations (for `inf_substB`) -/

theorem fragPre_headSc : fragPre.all (fun p => headSc p.2) = true := by decide +kernel
theorem fragEqs_sc : ∀ p ∈ fragEqs, sc 0 p.1 = true ∧ sc 0 p.2 = true := by
  have h : fragEqs.all (fun p => sc 0 p.1 && sc 0 p.2) = true := by decide +kernel
  intro p hp
  simpa using List.all_eq_true.1 h p hp

theorem fragTab_sc {ph : List (Name × Head)} (hph : ∀ p ∈ ph, headSc p.2 = true) :
    ∀ n h, fragTab ph n = some h → (∀ i T, h.Ts[i]? = some T → sc i T = true) ∧ sc h.Ts.length h.B = true := by
  intro n h hn
  have hm := GenTabs.lookup_mem' hn
  have : headSc h = true := by
    rcases List.mem_append.1 hm with hm | hm
    · exact List.all_eq_true.1 fragPre_headSc _ hm
    · exact hph _ hm
  exact ⟨headSc_T this, headSc_B this⟩

theorem sc_substB {σ : List Expr} {m : Nat} (hσ : ∀ a ∈ σ, sc m a = true) :
    ∀ {e : Expr}, sc σ.length e = true → sc m (substB σ e) = true
  | .bvar j, h => by
    simp only [sc, decide_eq_true_eq] at h
    simp only [substB]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact hσ _ (List.getElem_mem h)
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit (.natVal _), _ => rfl
  | .app f a, h => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, sc, sc_substB hσ h.1, sc_substB hσ h.2, Bool.and_self]
  | .lit (.strVal _), h | .fvar _ _, h | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _, h | .proj _ _ _, h => by
    simp [sc] at h

/-! ## typing -/

theorem inf_def {ph : List (Name × Head)} {Γ : List Sh} {k : Name} {res : Sh}
    (hk : fragTab ph k = some ⟨[], (Γ.map trS).reverse, trS res⟩) :
    Inf (fragTab ph) fragEqs (Γ.map trS) (Engine.apps (.const k []) (bvarsE Γ.length)) (trS res) :=
  inf_apps hk rfl (by simpa using chk_envAll (tab := fragTab ph) (eqs := fragEqs) (Γ := Γ) (Ts := []) (as := []) (fun _ => chk_nil) [])
    (substB_inst_trS _ _)

theorem inf_subst_N {ph : List (Name × Head)} {Γ' : List Sh} {Γ σ : List Expr} {e : Expr} {s : Sh}
    (hph : ∀ p ∈ ph, headSc p.2 = true) (h : Inf (fragTab ph) fragEqs (Γ'.map trS) e (trS s))
    (hσ : ∀ i T, (Γ'.map trS)[i]? = some T → Inf (fragTab ph) fragEqs Γ (σ.getD i (.bvar 0)) T) :
    Inf (fragTab ph) fragEqs Γ (substB σ e) (trS s) := by
  have := inf_substB (fragTab_sc hph) fragEqs_sc
    (by intro T hT; obtain ⟨s', _, rfl⟩ := List.mem_map.1 hT; exact GenNorm.sc_trS s') hσ h
  rwa [substB_closed (GenNorm.sc_trS s)] at this

theorem thm_assemble {ph : List (Name × Head)} {Ts : List Sh} {res : Sh} {name : Name} {lhs rhs : Expr}
    (hfl : flatSh res = true) (hl : sc Ts.length lhs = true) (hr : sc Ts.length rhs = true)
    (hL : Inf (fragTab ph) fragEqs (Ts.reverse.map trS) lhs (trS res))
    (hR : Inf (fragTab ph) fragEqs (Ts.reverse.map trS) rhs (trS res)) :
    ThmE ph ⟨name, Ts.map trS, AddOne.L1, trS res, lhs, rhs⟩ := by
  obtain ⟨T, hT, hT'⟩ := inf_trS (ph := ph) (Γ := Ts.reverse.map trS) res hfl
  refine thmOk_of (tab := fragTab ph) (eqs := fragEqs) ?_ ?_ (by simpa using hl) (by simpa using hr) ?_ ?_ ?_
  · simp only [List.all_map]; exact List.all_eq_true.2 fun s _ => GenNorm.sc_trS s
  · exact GenNorm.sc_trS res
  · simpa [List.map_reverse] using tyE_of hT hT'
  · simpa [List.map_reverse] using tyE_exact hL
  · simpa [List.map_reverse] using tyE_exact hR

theorem sc_defLhs (k : Name) (n : Nat) : sc n (Engine.apps (.const k []) (bvarsE n)) = true :=
  (sc_apps_iff n _ _).2 ⟨rfl, sc_bvarsE n⟩

/-! ## the plain equation -/

theorem defEq_plain_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    {n : String} {ps : List Sh} {res : Sh} {b : X} (hsn : sig n = some (ps, res))
    (hx : xsh sig kf ps.reverse b = some res) (hnc : noNC b = true)
    (hK : KTab sig ph kf (trName n) 0 ps.reverse b) :
    ThmE ph ⟨(trName n).str "eq", ps.map trS, AddOne.L1, trS res,
      Engine.apps (.const (trName n) []) (bvarsE ps.length), N (trName n) 0 ps.reverse b⟩ := by
  refine thm_assemble (hsig n ps res hsn).2 (sc_defLhs _ _) ?_ ?_ ?_
  · simpa using sc_N sig ⟨hres.2, hres.1⟩ kf (trName n) 0 ps.reverse b res hx hnc
  · have := inf_def (ph := ph) (Γ := ps.reverse) (k := trName n) (res := res)
      (by rw [List.map_reverse, List.reverse_reverse]; exact hdef n ps res hsn)
    simpa using this
  · exact inferN hdef hres kf (trName n) 0 ps.reverse b res (Nat.le_refl _) hx hnc hK

/-! ## the fuel loop's equations -/

theorem natC_eq : trS .nt = Tiny.natC := rfl

/-- an argument list at closed types, argument by argument -/
theorem chk_zip {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} : ∀ {Ts as done : List Expr}, Ts.length = as.length →
    (∀ x ∈ List.zip Ts as, ∃ s, x.1 = trS s ∧ Inf tab eqs Γ x.2 x.1) → Chk tab eqs Γ [] [] Ts as done
  | [], [], _, _, _ => chk_nil
  | T :: Ts, a :: as, _, hl, h => by
    obtain ⟨s, e, h1⟩ := h (T, a) (by simp)
    simp only at e h1
    subst e
    exact chk_consB h1 (by rw [substB_inst_trS]; simp) (chk_zip (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem _ hx))
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp at hl

theorem zip_bvars {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} : ∀ {rest : List Sh},
    (∀ (j : Nat) (T : Expr), (rest.reverse.map trS)[j]? = some T → Γ[j]? = some T) →
    ∀ x ∈ List.zip (rest.map trS) (bvarsE rest.length), ∃ s, x.1 = trS s ∧ Inf tab eqs Γ x.2 x.1
  | [], _, x, hx => by simp at hx
  | r :: rest, h, x, hx => by
    simp only [List.map_cons, List.length_cons, bvarsE, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨r, rfl, inf_bvar (h _ _ (by simp))⟩
    · refine zip_bvars (fun j T hj => h j T ?_) x hx
      rw [List.reverse_cons, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj

/-- the counter's argument `e` at place `c`, variables elsewhere -/
theorem inf_lhs_ctr {ph : List (Name × Head)} {Γ : List Expr} {k : Name} {c : Nat} {rest : List Sh} {res : Sh} {e : Expr}
    (hk : fragTab ph k = some ⟨[], (mv c (Sh.nt :: rest)).map trS, trS res⟩) (he : Inf (fragTab ph) fragEqs Γ e Tiny.natC)
    (h : ∀ (j : Nat) (T : Expr), (rest.reverse.map trS)[j]? = some T → Γ[j]? = some T) :
    Inf (fragTab ph) fragEqs Γ (Engine.apps (.const k []) (mv c (e :: bvarsE rest.length))) (trS res) := by
  have hb : ∀ m, (bvarsE m).length = m := by intro m; induction m <;> simp [bvarsE, *]
  refine inf_apps hk rfl (chk_zip ?_ fun x hx => ?_) (substB_inst_trS _ _)
  · simp [mv_length, hb]
  · simp only at hx
    rw [← mv_map, mv_zip _ _ _ (by simp [hb]), mv_mem, List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨.nt, rfl, he⟩
    · exact zip_bvars h x hx

/-- the substitution of a loop's equation, position by position -/
theorem hσ_ctr {ph : List (Name × Head)} {Γ : List Expr} {fi : Nat} {rest : List Sh} {e : Expr} (hf : fi ≤ rest.length)
    (he : Inf (fragTab ph) fragEqs Γ e Tiny.natC) (h : ∀ (j : Nat) (T : Expr), (rest.reverse.map trS)[j]? = some T → Γ[j]? = some T) :
    ∀ i T, ((mv fi (Sh.nt :: rest.reverse)).map trS)[i]? = some T → Inf (fragTab ph) fragEqs Γ ((ctrSub fi rest.length e).getD i (.bvar 0)) T := by
  intro i T hT
  rw [← mv_map, List.map_cons] at hT
  have hfr : fi ≤ (rest.reverse.map trS).length := by simpa using hf
  have hfb : fi ≤ ((List.range rest.length).map Expr.bvar).length := by simpa using hf
  have hbv : ∀ j, j < rest.length → ((List.range rest.length).map Expr.bvar)[j]? = some (.bvar j) := fun j hj => by simp [hj]
  rw [List.getD_eq_getElem?_getD, ctrSub]
  rcases Nat.lt_trichotomy i fi with hi | hi | hi
  · rw [Gen.mv_get_lt hfr hi] at hT
    rw [Gen.mv_get_lt hfb hi, hbv i (by omega)]; exact inf_bvar (h _ _ hT)
  · subst hi
    rw [Gen.mv_get hfr] at hT; cases hT
    rw [Gen.mv_get hfb]; exact he
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Gen.mv_get_gt hfr (by omega)] at hT
    have hj : j < rest.length := by have := (List.getElem?_eq_some_iff.1 hT).1; simpa using this
    rw [Gen.mv_get_gt hfb (by omega), hbv j hj]; exact inf_bvar (h _ _ hT)

theorem sc_ctr {n c m : Nat} {e : Expr} {L : List Expr} (hL : ∀ a ∈ L, sc m a = true) (hn : m ≤ n) (he : sc n e = true) :
    ∀ a ∈ mv c (e :: L), sc n a = true := fun a ha => by
  rcases List.mem_cons.1 (mv_mem.1 ha) with rfl | ha
  · exact he
  · exact Engine.sc_mono hn (hL a ha)

theorem defEq_zero_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {c fi : Nat} {rest : List Sh} (hc : c + fi = rest.length) {res : Sh} {z : X} {zP : Nat} (hsn : sig n = some (mv c (Sh.nt :: rest), res))
    (hx : xsh sig kf (mv c (Sh.nt :: rest)).reverse z = some res) (hnc : noNC z = true)
    (hK : KTab sig ph kf (trName n) zP (mv c (Sh.nt :: rest)).reverse z)
    (hsc : sc (mv c (Sh.nt :: rest)).length (N (trName n) zP (mv c (Sh.nt :: rest)).reverse z) = true) :
    ThmE ph ⟨(trName n).str "zero", rest.map trS, AddOne.L1, trS res,
      Engine.apps (.const (trName n) []) (mv c (.lit (.natVal 0) :: bvarsE rest.length)),
      substB (ctrSub fi rest.length (.lit (.natVal 0))) (N (trName n) zP (mv c (Sh.nt :: rest)).reverse z)⟩ := by
  refine thm_assemble (hsig n _ res hsn).2 ?_ ?_ ?_ ?_
  · exact (sc_apps_iff _ _ _).2 ⟨rfl, sc_ctr (sc_bvarsE _) (Nat.le_refl _) rfl⟩
  · refine sc_substB (m := rest.length) ?_ (by simpa [ctrSub, mv_length] using hsc)
    exact sc_ctr (m := rest.length) (by simp [sc]) (Nat.le_refl _) rfl
  · exact inf_lhs_ctr (hdef n _ res hsn) inf_lit fun _ _ h => h
  · refine inf_subst_N hph (inferN hdef hres kf (trName n) zP (mv c (Sh.nt :: rest)).reverse z res (Nat.le_refl _) hx hnc hK) ?_
    rw [Gen.mv_reverse hc]; exact hσ_ctr (by omega) inf_lit fun _ _ h => h

theorem inf_succ_bvar {ph : List (Name × Head)} {Γ : List Expr} {j : Nat} (h : Γ[j]? = some Tiny.natC) :
    Inf (fragTab ph) fragEqs Γ (.app Tiny.succC (.bvar j)) Tiny.natC :=
  inf_apps (h := _) (as := [.bvar j]) rfl rfl (chk_consB (inf_bvar h) (by decide) chk_nil) rfl

theorem defEq_succ_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {c fi : Nat} {rest : List Sh} (hc : c + fi = rest.length) {res : Sh} {s : X} {sP : Nat} (hsn : sig n = some (mv c (Sh.nt :: rest), res))
    (hx : xsh sig kf (Sh.nt :: (mv c (Sh.nt :: rest)).reverse) s = some res) (hnc : noNC s = true)
    (hK : KTab sig ph kf (trName n) sP (Sh.nt :: (mv c (Sh.nt :: rest)).reverse) s)
    (hsc : sc ((mv c (Sh.nt :: rest)).length + 1) (N (trName n) sP (Sh.nt :: (mv c (Sh.nt :: rest)).reverse) s) = true) :
    ThmE ph ⟨(trName n).str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
      Engine.apps (.const (trName n) []) (mv c (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length)),
      substB (loopSub fi rest.length) (N (trName n) sP (Sh.nt :: (mv c (Sh.nt :: rest)).reverse) s)⟩ := by
  have hG : ((Sh.nt :: rest).reverse.map trS) = rest.reverse.map trS ++ [Tiny.natC] := by simp [natC_eq]
  have hbig : ∀ (j : Nat) (T : Expr), (rest.reverse.map trS)[j]? = some T → ((Sh.nt :: rest).reverse.map trS)[j]? = some T := fun j T h => by
    rw [hG, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  have hl : ((Sh.nt :: rest).reverse.map trS)[rest.length]? = some Tiny.natC := by simp [natC_eq]
  refine thm_assemble (hsig n _ res hsn).2 ?_ ?_ ?_ ?_
  · exact (sc_apps_iff _ _ _).2 ⟨rfl, sc_ctr (sc_bvarsE _) (by simp) (by simp [sc, Tiny.succC])⟩
  · refine sc_substB (m := (Sh.nt :: rest).length) ?_ (by simpa [loopSub, ctrSub, mv_length] using hsc)
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [sc]
    · exact sc_ctr (m := rest.length) (by simp [sc]) (by simp) (by simp [sc, Tiny.succC]) a ha
  · exact inf_lhs_ctr (hdef n _ res hsn) (inf_succ_bvar hl) hbig
  · refine inf_subst_N hph (inferN hdef hres kf (trName n) sP (Sh.nt :: (mv c (Sh.nt :: rest)).reverse) s res (Nat.le_refl _) hx hnc hK) ?_
    intro i T hT
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hT; subst hT
      exact inf_bvar hl
    | succ i =>
      rw [List.map_cons, List.getElem?_cons_succ, Gen.mv_reverse hc] at hT
      exact hσ_ctr (by omega) (inf_succ_bvar hl) hbig i T hT

end Bridge.Gen.InferN
