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
    (closed_trS _ _)

theorem inf_subst_N {ph : List (Name × Head)} {Γ' : List Sh} {Γ σ : List Expr} {e : Expr} {s : Sh}
    (hph : ∀ p ∈ ph, headSc p.2 = true) (h : Inf (fragTab ph) fragEqs (Γ'.map trS) e (trS s))
    (hσ : ∀ i T, (Γ'.map trS)[i]? = some T → Inf (fragTab ph) fragEqs Γ (σ.getD i (.bvar 0)) T) :
    Inf (fragTab ph) fragEqs Γ (substB σ e) (trS s) := by
  have := inf_substB (fragTab_sc hph) fragEqs_sc
    (by intro T hT; obtain ⟨s', _, rfl⟩ := List.mem_map.1 hT; exact GenIte.sc_trS s') hσ h
  rwa [substB_closed (GenIte.sc_trS s)] at this

theorem thm_assemble {ph : List (Name × Head)} {Ts : List Sh} {res : Sh} {name : Name} {lhs rhs : Expr}
    (hfl : flatSh res = true) (hl : sc Ts.length lhs = true) (hr : sc Ts.length rhs = true)
    (hL : Inf (fragTab ph) fragEqs (Ts.reverse.map trS) lhs (trS res))
    (hR : Inf (fragTab ph) fragEqs (Ts.reverse.map trS) rhs (trS res)) :
    ThmE ph ⟨name, Ts.map trS, AddOne.L1, trS res, lhs, rhs⟩ := by
  obtain ⟨T, hT, hT'⟩ := inf_trS (ph := ph) (Γ := Ts.reverse.map trS) res hfl
  refine thmOk_of (tab := fragTab ph) (eqs := fragEqs) ?_ ?_ (by simpa using hl) (by simpa using hr) ?_ ?_ ?_
  · simp only [List.all_map]; exact List.all_eq_true.2 fun s _ => GenIte.sc_trS s
  · exact GenIte.sc_trS res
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

theorem inf_lhs_zero {ph : List (Name × Head)} {k : Name} {rest : List Sh} {res : Sh}
    (hk : fragTab ph k = some ⟨[], (Sh.nt :: rest).map trS, trS res⟩) :
    Inf (fragTab ph) fragEqs (rest.reverse.map trS)
      (Engine.apps (.const k []) (.lit (.natVal 0) :: bvarsE rest.length)) (trS res) := by
  refine inf_apps hk rfl ?_ (closed_trS _ _)
  refine chk_consB inf_lit (by rw [closed_trS]; decide) ?_
  simpa using chk_envAll (tab := fragTab ph) (eqs := fragEqs) (Γ := rest.reverse) (Ts := []) (as := [])
    (fun _ => chk_nil) [.lit (.natVal 0)]

theorem hσ_zero {ph : List (Name × Head)} (rest : List Sh) :
    ∀ i T, (((Sh.nt :: rest).reverse).map trS)[i]? = some T →
      Inf (fragTab ph) fragEqs (rest.reverse.map trS)
        (((List.range rest.length).map Expr.bvar ++ [(Expr.lit (.natVal 0))]).getD i (.bvar 0)) T := by
  intro i T hT
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hT
  by_cases hi : i < rest.length
  · rw [List.getElem?_append_left (by simpa using hi)] at hT
    have : ((List.range rest.length).map Expr.bvar ++ [(Expr.lit (.natVal 0))]).getD i (.bvar 0) = .bvar i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    rw [this]
    exact inf_bvar hT
  · by_cases he : i = rest.length
    · subst he
      rw [List.getElem?_append_right (by simp)] at hT
      simp at hT
      subst hT
      have : ((List.range rest.length).map Expr.bvar ++ [(Expr.lit (.natVal 0))]).getD rest.length (.bvar 0) = Expr.lit (.natVal 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp
      rw [this]
      exact inf_lit
    · rw [List.getElem?_append_right (by simp; omega)] at hT
      simp at hT
      rw [show i - rest.length = (i - rest.length - 1) + 1 by omega] at hT
      simp at hT

theorem defEq_zero_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {rest : List Sh} {res : Sh} {z : X} {zP : Nat} (hsn : sig n = some (Sh.nt :: rest, res))
    (hx : xsh sig kf (Sh.nt :: rest).reverse z = some res) (hnc : noNC z = true)
    (hK : KTab sig ph kf (trName n) zP (Sh.nt :: rest).reverse z)
    (hsc : sc (Sh.nt :: rest).length (N (trName n) zP (Sh.nt :: rest).reverse z) = true) :
    ThmE ph ⟨(trName n).str "zero", rest.map trS, AddOne.L1, trS res,
      Engine.apps (.const (trName n) []) (.lit (.natVal 0) :: bvarsE rest.length),
      substB ((List.range rest.length).map Expr.bvar ++ [Expr.lit (.natVal 0)])
        (N (trName n) zP (Sh.nt :: rest).reverse z)⟩ := by
  refine thm_assemble (hsig n _ res hsn).2 ?_ ?_ ?_ ?_
  · refine (sc_apps_iff _ _ _).2 ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · rfl
    · exact sc_bvarsE _ a ha
  · refine sc_substB (m := rest.length) ?_ (by simpa using hsc)
    intro a ha
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ha
    rcases ha with ⟨j, hj, rfl⟩ | rfl
    · simpa [sc] using hj
    · rfl
  · simpa using inf_lhs_zero (ph := ph) (k := trName n) (rest := rest) (res := res) (hdef n _ res hsn)
  · exact inf_subst_N hph (inferN hdef hres kf (trName n) zP (Sh.nt :: rest).reverse z res (Nat.le_refl _) hx hnc hK)
      (hσ_zero rest)

theorem inf_succ_bvar {ph : List (Name × Head)} {Γ : List Expr} {j : Nat} (h : Γ[j]? = some Tiny.natC) :
    Inf (fragTab ph) fragEqs Γ (.app Tiny.succC (.bvar j)) Tiny.natC :=
  inf_apps (h := _) (as := [.bvar j]) rfl rfl (chk_consB (inf_bvar h) (by decide) chk_nil) rfl

theorem inf_lhs_succ {ph : List (Name × Head)} {k : Name} {rest : List Sh} {res : Sh}
    (hk : fragTab ph k = some ⟨[], (Sh.nt :: rest).map trS, trS res⟩) :
    Inf (fragTab ph) fragEqs ((Sh.nt :: rest).reverse.map trS)
      (Engine.apps (.const k []) (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length)) (trS res) := by
  refine inf_apps hk rfl ?_ (closed_trS _ _)
  have hl : ((Sh.nt :: rest).reverse.map trS)[rest.length]? = some Tiny.natC := by
    simp [natC_eq]
  refine chk_consB (inf_succ_bvar hl) (by rw [closed_trS]; decide) ?_
  have e : ((Sh.nt :: rest).reverse).take rest.length = rest.reverse := by
    simp
  have := chk_env (tab := fragTab ph) (eqs := fragEqs) (Γ := (Sh.nt :: rest).reverse) (Ts := []) (as := [])
    (fun _ => chk_nil) rest.length (by simp) [.app Tiny.succC (.bvar rest.length)]
  rw [e] at this
  simpa using this

theorem hσ_succ {ph : List (Name × Head)} (rest : List Sh) :
    ∀ i T, ((Sh.nt :: (Sh.nt :: rest).reverse).map trS)[i]? = some T →
      Inf (fragTab ph) fragEqs ((Sh.nt :: rest).reverse.map trS)
        ((loopSub (Sh.nt :: rest).length).getD i (.bvar 0)) T := by
  intro i T hT
  have hlen : (Sh.nt :: rest).length - 1 = rest.length := by simp
  have hG : ((Sh.nt :: rest).reverse.map trS) = rest.reverse.map trS ++ [Tiny.natC] := by
    simp [natC_eq]
  simp only [loopSub, hlen]
  cases i with
  | zero =>
    simp only [List.getD_cons_zero, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hT ⊢
    subst hT
    exact inf_bvar (by rw [hG, List.getElem?_append_right (by simp)]; simp [natC_eq])
  | succ i =>
    simp only [List.getD_cons_succ, List.map_cons, List.getElem?_cons_succ] at hT ⊢
    rw [hG] at hT ⊢
    by_cases hi : i < rest.length
    · have e : ((List.range rest.length).map Expr.bvar ++ [Expr.app Tiny.succC (.bvar rest.length)]).getD i (.bvar 0)
          = .bvar i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
        simp [hi]
      rw [e]
      exact inf_bvar (by rw [List.getElem?_append_left (by simpa using hi)] ; rw [List.getElem?_append_left (by simpa using hi)] at hT; exact hT)
    · by_cases he : i = rest.length
      · subst he
        rw [List.getElem?_append_right (by simp)] at hT
        simp at hT
        subst hT
        have e : ((List.range rest.length).map Expr.bvar ++ [Expr.app Tiny.succC (.bvar rest.length)]).getD rest.length (.bvar 0)
            = .app Tiny.succC (.bvar rest.length) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
          simp
        rw [e]
        exact inf_succ_bvar (by rw [List.getElem?_append_right (by simp)]; simp)
      · rw [List.getElem?_append_right (by simp; omega)] at hT
        simp at hT
        rw [show i - rest.length = (i - rest.length - 1) + 1 by omega] at hT
        simp at hT

theorem defEq_succ_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {rest : List Sh} {res : Sh} {s : X} {sP : Nat} (hsn : sig n = some (Sh.nt :: rest, res))
    (hx : xsh sig kf (Sh.nt :: (Sh.nt :: rest).reverse) s = some res) (hnc : noNC s = true)
    (hK : KTab sig ph kf (trName n) sP (Sh.nt :: (Sh.nt :: rest).reverse) s)
    (hsc : sc ((Sh.nt :: rest).length + 1) (N (trName n) sP (Sh.nt :: (Sh.nt :: rest).reverse) s) = true) :
    ThmE ph ⟨(trName n).str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
      Engine.apps (.const (trName n) []) (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length),
      substB (loopSub (Sh.nt :: rest).length) (N (trName n) sP (Sh.nt :: (Sh.nt :: rest).reverse) s)⟩ := by
  refine thm_assemble (hsig n _ res hsn).2 ?_ ?_ ?_ ?_
  · refine (sc_apps_iff _ _ _).2 ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [sc, Tiny.succC]
    · exact GenNorm.sc_mono (by simp) (sc_bvarsE _ a ha)
  · have hlen : (Sh.nt :: rest).length - 1 = rest.length := by simp
    refine sc_substB (m := (Sh.nt :: rest).length) ?_ (by simpa [loopSub, hlen] using hsc)
    intro a ha
    simp only [loopSub, hlen, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at ha
    rcases ha with rfl | ⟨j, hj, rfl⟩ | rfl | h
    · simp [sc]
    · simp only [sc, decide_eq_true_eq]; simp; omega
    · simp [sc, Tiny.succC]
    · simp at h
  · simpa using inf_lhs_succ (ph := ph) (k := trName n) (rest := rest) (res := res) (hdef n _ res hsn)
  · exact inf_subst_N hph (inferN hdef hres kf (trName n) sP (Sh.nt :: (Sh.nt :: rest).reverse) s res (Nat.le_refl _) hx hnc hK)
      (hσ_succ rest)

/-! ## the def's own equations (without the aux equations of `defEqs`) -/

/-- the def's own equation(s): `defEqs` without the appended aux equations -/
def ownEqs : String × X × X → List Thm
  | (n, ty, val) =>
    match sigTy ty with
    | none => []
    | some (ps, res) =>
      match strip ps.length val with
      | none => []
      | some b =>
        let name := trName n
        match b with
        | .app (.app (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)) z) (.lam T s) =>
          let zP := 2 + size (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi))
          let sP := 1 + size (.app (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)) z) + 1 + size T
          if fi + 1 = ps.length ∧ ps.head? = some .nt then
            let rest := ps.tail
            let zSub := (List.range rest.length).map .bvar ++ [.lit (.natVal 0)]
            [⟨name.str "zero", rest.map trS, AddOne.L1, trS res,
                Engine.apps (.const name []) (.lit (.natVal 0) :: bvarsE rest.length),
                substB zSub (N name zP ps.reverse z)⟩,
             ⟨name.str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
                Engine.apps (.const name []) (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length),
                substB (loopSub ps.length) (N name sP (.nt :: ps.reverse) s)⟩]
          else []
        | _ =>
          [⟨name.str "eq", ps.map trS, AddOne.L1, trS res, Engine.apps (.const name []) (bvarsE ps.length),
            N name 0 ps.reverse b⟩]

theorem ownEqs_sub (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X) :
    ∀ t ∈ ownEqs e, t ∈ defEqs sig k e := by
  obtain ⟨n, ty, v⟩ := e
  intro t ht
  simp only [ownEqs] at ht
  simp only [defEqs]
  split at ht
  · cases ht
  · rename_i ps res hty
    simp only [hty]
    split at ht
    · cases ht
    · rename_i b hs
      simp only [hs]
      split at ht
      · rename_i ls M fi z T s
        simp only
        split at ht
        · rename_i hc
          simp only [hc]
          rcases List.mem_cons.1 ht with rfl | ht
          · simp
          · rcases List.mem_cons.1 ht with rfl | ht
            · simp
            · cases ht
        · cases ht
      · rename_i hne
        split
        · exact (hne _ _ _ _ _ _ rfl).elim
        · rcases List.mem_cons.1 ht with rfl | ht
          · simp
          · cases ht


/-! ## the def's own equations pass `Thm.ok` -/

theorem defEqs_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {ty v : X} (hsn : sig n = sigTy ty) (he : entryOkB sig kf (n, ty, v) = true)
    (hK : ∀ t ∈ defEqs sig kf (n, ty, v), ∀ m h, auxHead t = some (m, h) → fragTab ph m = some h) :
    ∀ t ∈ ownEqs (n, ty, v), ThmE ph t := by
  unfold entryOkB at he
  simp only at he
  split at he
  · rename_i ps res hty
    split at he
    · rename_i b hs
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      have hsn' : sig n = some (ps, res) := by rw [hsn, hty]
      rcases bodyOk_of he.2 with ⟨hnc, hx⟩ | ⟨ls, Mo, fi, z, T, s, rfl, hfi, hhd, hncz, hncs, hxz, hxs, hsz, hss⟩
      · obtain ⟨hmem, haux⟩ := defEqs_plain (sig := sig) (k := kf) (n := n) (ty := ty) (body := v) hty hs hnc
        have hown : ownEqs (n, ty, v) = [⟨(trName n).str "eq", ps.map trS, AddOne.L1, trS res,
            Engine.apps (.const (trName n) []) (bvarsE ps.length), N (trName n) 0 ps.reverse b⟩] := by
          simp only [ownEqs, hty, hs]
          split
          · simp [noNC, noNC_apps, outside] at hnc
          · rfl
        intro t ht
        rw [hown] at ht
        obtain rfl := List.mem_singleton.1 ht
        exact defEq_plain_ok hdef hres hsig hsn' hx hnc (fun t ht' => hK t (haux t ht'))
      · obtain ⟨hmz, hms, haz, has⟩ := defEqs_loop (sig := sig) (k := kf) (n := n) (ty := ty) (body := v)
          (ls := ls) (Mo := Mo) (z := z) (T := T) (s := s) (fi := fi) hty hs hfi hhd
        cases ps with
        | nil => simp at hhd
        | cons p rest =>
          have hp : p = Sh.nt := by simpa using hhd
          subst hp
          have hown : ownEqs (n, ty, v) = [⟨(trName n).str "zero", rest.map trS, AddOne.L1, trS res,
              Engine.apps (.const (trName n) []) (.lit (.natVal 0) :: bvarsE rest.length),
              substB ((List.range rest.length).map Expr.bvar ++ [Expr.lit (.natVal 0)])
                (N (trName n) (loopZPos ls Mo fi) (Sh.nt :: rest).reverse z)⟩,
            ⟨(trName n).str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
              Engine.apps (.const (trName n) []) (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length),
              substB (loopSub (Sh.nt :: rest).length)
                (N (trName n) (loopSPos ls Mo fi z T) (Sh.nt :: (Sh.nt :: rest).reverse) s)⟩] := by
            simp only [ownEqs, hty, hs, loopZPos, loopSPos]
            simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil, hfi, hhd, and_self, ite_true]
            rfl
          intro t ht
          rw [hown] at ht
          rcases List.mem_cons.1 ht with rfl | ht
          · exact defEq_zero_ok hdef hres hsig hph hsn' hxz hncz (fun t ht' => hK t (haz t ht')) hsz
          · obtain rfl := List.mem_singleton.1 ht
            exact defEq_succ_ok hdef hres hsig hph hsn' hxs hncs (fun t ht' => hK t (has t ht')) hss
    · cases he
  · cases he

/-- the def's own equations are in `defEqs` and pass `Thm.ok` -/
theorem defEqs_own_ok {sig : String → Option (List Sh × Sh)} {ph : List (Name × Head)} {kf : Nat}
    (hdef : DefTab sig ph) (hres : sig "Prod.casesOn" = none ∧ sig "ite" = none) (hsig : SigFlat sig)
    (hph : ∀ p ∈ ph, headSc p.2 = true)
    {n : String} {ty v : X} (hsn : sig n = sigTy ty) (he : entryOkB sig kf (n, ty, v) = true)
    (hK : ∀ t ∈ defEqs sig kf (n, ty, v), ∀ m h, auxHead t = some (m, h) → fragTab ph m = some h) :
    ∀ t ∈ ownEqs (n, ty, v), t ∈ defEqs sig kf (n, ty, v) ∧ ThmE ph t :=
  fun t ht => ⟨ownEqs_sub sig kf _ t ht, defEqs_ok hdef hres hsig hph hsn he hK t ht⟩

end Bridge.Gen.InferN
