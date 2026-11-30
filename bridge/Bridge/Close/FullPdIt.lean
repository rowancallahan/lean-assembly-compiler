/- Bridge.Close.FullPdIt (PROGCK-ALT-A): the `.it` and `.pd` kinds of `FullOk` (`kindB` at the FULL program table).
* `.it s`: `itB` at `closeTab`, from `itB_tab` (fuel `itBound`).
* `.pd`: WIP. -/
import Bridge.Close.Kinds
import Bridge.Close.ItTab
import Bridge.Close.NGood
import Bridge.Close.ItClosed
import Bridge.GenScope
import Bridge.Close.Stored
import Bridge.Gen.AuxTab

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- the fuel the `.it` records need -/
def itBound (L : List RK) : Nat :=
  L.foldr (fun x acc => match x with | .it s => max (3 * pc s + 4) acc | _ => acc) 13

theorem itBound_ge : ∀ (L : List RK), 13 ≤ itBound L ∧ ∀ s, RK.it s ∈ L → 3 * pc s + 4 ≤ itBound L
  | [] => ⟨Nat.le_refl _, fun s h => by simp at h⟩
  | x :: L => by
    obtain ⟨h1, h2⟩ := itBound_ge L
    cases x with
    | it s0 =>
      simp only [itBound, List.foldr_cons] at h1 h2 ⊢
      refine ⟨Nat.le_trans h1 (Nat.le_max_right _ _), fun s h => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · cases h; exact Nat.le_max_left _ _
      · exact Nat.le_trans (h2 s h) (Nat.le_max_right _ _)
    | _ =>
      simp only [itBound, List.foldr_cons] at h1 h2 ⊢
      exact ⟨h1, fun s h => h2 s (by simpa using h)⟩

theorem tabB_nil (tabF : Tab) : tabB tabF [] = tabF := by
  funext n; simp [tabB, tabOff, recNames]

/-- **the `.it` records pass `itB` at the full table** -/
theorem kindB_it (K kf : Nat) (o : List (String × X × X)) (hK : itBound (genClose kf o) ≤ K) :
    ∀ s, RK.it s ∈ genClose kf o →
      kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) (.it s) = true := by
  intro s hs
  obtain ⟨h13, hb⟩ := itBound_ge (genClose kf o)
  have := itB_tab (Gen.progHeadsF kf o) [] rfl s K (Nat.le_trans h13 hK) (Nat.le_trans (hb s hs) hK)
  rw [tabB_nil] at this
  exact this

/-! ## `.pd`: the local conjuncts of `pdB` -/

theorem wfk_piV_gen : ∀ (Ts : List Expr) (k : Nat) {S : Expr}, (∀ T ∈ Ts, EngineLam.wfk 0 T = true) →
    EngineLam.wfk (k + Ts.length) S = true → EngineLam.wfk k (piV Ts S) = true
  | [], k, S, _, hS => by show EngineLam.wfk k S = true; simpa using hS
  | T :: Ts, k, S, hT, hS => by
    show (EngineLam.wfk k T && EngineLam.wfk (k + 1) (piV Ts S)) = true
    rw [wfk_mono (Nat.zero_le k) (hT T List.mem_cons_self),
      wfk_piV_gen Ts (k + 1) (fun T h => hT T (List.mem_cons_of_mem _ h)) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hS)]
    rfl

theorem wfk_lamV_gen : ∀ (Ts : List Expr) (k : Nat) {S : Expr}, (∀ T ∈ Ts, EngineLam.wfk 0 T = true) →
    EngineLam.wfk (k + Ts.length) S = true → EngineLam.wfk k (Gen.lamV Ts S) = true
  | [], k, S, _, hS => by show EngineLam.wfk k S = true; simpa using hS
  | T :: Ts, k, S, hT, hS => by
    show (EngineLam.wfk k T && EngineLam.wfk (k + 1) (Gen.lamV Ts S)) = true
    rw [wfk_mono (Nat.zero_le k) (hT T List.mem_cons_self),
      wfk_lamV_gen Ts (k + 1) (fun T h => hT T (List.mem_cons_of_mem _ h)) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hS)]
    rfl

theorem noC_of_allC' {n : Name} (hn : closeName n = true) :
    ∀ e : Expr, allC (fun m => !closeName m) e = true → noC n e = true
  | .const m _, h => by
    simp only [allC, Bool.not_eq_true'] at h
    simp only [noC, bne_iff_ne, ne_eq]
    rintro rfl; rw [hn] at h; cases h
  | .app f a, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC' hn f h.1, noC_of_allC' hn a h.2⟩
  | .lam t b _, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC' hn t h.1, noC_of_allC' hn b h.2⟩
  | .forallE t b _, h => by
    simp only [allC, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC' hn t h.1, noC_of_allC' hn b h.2⟩
  | .proj _ _ e, h => by simp only [allC] at h; simp only [noC]; exact noC_of_allC' hn e h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit (.natVal _), _ => by simp [noC]
  | .lit (.strVal _), h => by simp [allC] at h
  | .letE _ _ _, h => by simp [allC] at h

theorem fragEqs_close : Gen.fragEqs.all (fun q => allC (fun m => !closeName m) q.1) = true := by decide +kernel

theorem fragEqs_noC' {n : Name} (hn : closeName n = true) : ∀ q ∈ Gen.fragEqs, noC n q.1 = true :=
  fun q hq => noC_of_allC' hn _ (List.all_eq_true.mp fragEqs_close q hq)

theorem str_ne_self' (k : Name) (s : String) : k.str s ≠ k := by
  intro h; have := congrArg sizeOf h; simp at this; omega

theorem str_ne_one (k : Name) (a : String) : k.str "eq" ≠ .str .anonymous a ∨ a = "eq" := by
  by_cases h : a = "eq"
  · exact .inr h
  · left; intro e; injection e with _ e; exact h e.symm

/-- **`pdB` at the full table**, from the record's typing facts (`nok`, the N-form's `tyOk`, scoping), the aux-def
conjunct, and a closeName def name -/
theorem pdB_full (ph : List (Name × Head)) (R : List (List Ent)) (K : Nat)
    (sig : String → Option (List Sh × Sh)) (kf : Nat) (ps : List Sh) (res : Sh) (b : X) (n : Name)
    (hn : closeName n = true) (hn' : closeName (n.str "eq") = true) (hK : 13 ≤ K) (hKs : ∀ s ∈ res :: ps, 3 * pc s + 4 ≤ K)
    (hnok : nok sig kf K (closeTab ph) Gen.fragEqs n 0 ps.reverse b = true)
    (haux : (auxRecs sig kf n 0 ps.reverse b).all (fun p => p.1 != n &&
      (match closeTab ph p.1 with | some h => h.ps.isEmpty | none => false) && R.any (fun g => (defsOf g).contains p))
      = true)
    (hty : tyOk (closeTab ph) Gen.fragEqs (ps.reverse.map trS) K (N n 0 ps.reverse b) (trS res) = true)
    (hwb : EngineLam.wfk ps.length (tr b) = true) (hwN : EngineLam.wfk ps.length (N n 0 ps.reverse b) = true) :
    pdB (closeTab ph) Gen.fragEqs K sig kf R ps res b n (n.str "eq") = true := by
  have hProd : closeTab ph (nm "Prod") = some GenIte.prodHead := by
    have := tab_good ph [] rfl (n := nm "Prod") (by decide +kernel)
    rw [tabB_nil] at this; rw [this]; decide +kernel
  have hdeq := deqB_tab ph [] rfl K hK
  rw [tabB_nil] at hdeq
  have hsort : ∀ s ∈ res :: ps, tyOk (closeTab ph) Gen.fragEqs [] K (trS s) (.sort L1) = true := by
    intro s hs; have := trS_tab ph [] rfl s K (hKs s hs); rwa [tabB_nil] at this
  have hF : n ≠ falseName := fun e => by subst e; revert hn; decide
  have hE : n ≠ eqName := fun e => by subst e; revert hn; decide
  have hF' : n.str "eq" ≠ falseName := by
    rcases str_ne_one n "False" with h | h
    · exact h
    · exact absurd h (by decide)
  have hE' : n.str "eq" ≠ eqName := by
    rcases str_ne_one n "Eq" with h | h
    · exact h
    · exact absurd h (by decide)
  have hTs : ∀ T ∈ ps.map trS, EngineLam.wfk 0 T = true := by
    intro T hT; simp only [List.mem_map] at hT; obtain ⟨s, -, rfl⟩ := hT; exact wfk_trS 0 s
  have GPs : ∀ T ∈ ps.map trS, GP T := by
    intro T hT; simp only [List.mem_map] at hT; obtain ⟨s, -, rfl⟩ := hT; exact GP_trS s
  have hecl1 : ecl (Gen.lamV (ps.map trS) (tr b)) = true := ((GP_lamV _ _).mpr ⟨GPs, GP_tr b⟩).1
  have hecl2 : ecl (piV (ps.map trS) (trS res)) = true := ((GP_piV _ _).mpr ⟨GPs, GP_trS res⟩).1
  have hecl3 : ecl (pdStmt ps res b n) = true := by
    unfold pdStmt
    refine ((GP_piV _ _).mpr ⟨GPs, GP_eqE rfl (GP_trS res) ((GP_apps _ _).mpr ⟨GP_const.mpr rfl, GP_bvarsE _⟩)
      (GP_N _ _ _ _)⟩).1
  have hw1 : EngineLam.wfk 0 (Gen.lamV (ps.map trS) (tr b)) = true :=
    wfk_lamV_gen _ 0 hTs (by simpa using hwb)
  have hw2 : EngineLam.wfk 0 (piV (ps.map trS) (trS res)) = true := wfk_piV _ hTs (wfk_trS 0 res)
  have hw3 : EngineLam.wfk 0 (pdStmt ps res b n) = true := by
    unfold pdStmt
    refine wfk_piV_gen _ 0 hTs ?_
    simp only [List.length_map, Nat.zero_add, eqE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨⟨⟨trivial, wfk_trS _ res⟩, TySubst.sc_wfk ?_⟩, hwN⟩
    exact (sc_apps_iff _ _ _).mpr ⟨rfl, sc_bvarsE _⟩
  have hnoC : ∀ q ∈ Gen.fragEqs, noC n q.1 = true ∧ noC (n.str "eq") q.1 = true := by
    intro q hq
    exact ⟨fragEqs_noC' hn q hq, fragEqs_noC' hn' q hq⟩
  unfold pdB
  simp only [hProd, hdeq, hnok, haux, hty, hecl1, hecl2, hecl3, hw1, hw2, hw3, Bool.and_eq_true, beq_self_eq_true,
    bne_iff_ne, ne_eq, true_and, and_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨str_ne_self' n "eq", hF⟩, hE⟩, hF'⟩, hE'⟩, haux⟩,
    List.all_eq_true.mpr fun s hs => hsort s (List.mem_cons_of_mem _ hs)⟩, hsort res List.mem_cons_self⟩,
    List.all_eq_true.mpr fun q hq => by simp [(hnoC q hq).1, (hnoC q hq).2]⟩

/-! ## `pdB`'s aux-def conjunct: every `auxRecs` entry is a record's def (WIP) -/

/-- the typing `auxRecs` and `auxEqs` agree under: every `let` body and `ite` branch it visits is shaped -/
def AT (sig : String → Option (List Sh × Sh)) (kf : Nat) : List Sh → X → Prop
  | Γ, .lt _ _ v b => match xsh sig kf Γ v with
    | some sv => (xsh sig kf (sv :: Γ) b).isSome ∧ AT sig kf Γ v ∧ AT sig kf (sv :: Γ) b
    | none => True
  | Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) v) (.lam _ (.lam _ body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => (xsh sig kf (r :: l :: Γ) body).isSome ∧ AT sig kf Γ v ∧ AT sig kf (r :: l :: Γ) body
    | _ => True
  | Γ, .app (.app (.app (.app (.app (.c "ite" _) _) c) _) t) f =>
    (xsh sig kf Γ t).isSome ∧ AT sig kf Γ c ∧ AT sig kf Γ t ∧ AT sig kf Γ f
  | Γ, .app f a => AT sig kf Γ f ∧ AT sig kf Γ a
  | _, _ => True

theorem def_auxThm {name : Name} (hk : Gen.auxName? (name.str "eq") = some name) (Ts : List Sh) (S : Sh) (rhs : Expr) :
    ∃ y, thmRK (auxThm name Ts S rhs) = some y ∧ (name, Gen.lamV (Ts.map trS).reverse rhs) ∈ defsOf y.toG := by
  have hk' : Gen.auxName? (auxThm name Ts S rhs).n = some name := hk
  refine ⟨.aux (auxThm name Ts S rhs) name (.regular 1), ?_, by simp [RK.toG, defsOf, auxThm]⟩
  unfold thmRK; rw [hk']; simp only
  rw [show (auxThm name Ts S rhs).lhs = Engine.apps (.const name []) (bvarsE Ts.length) from rfl, pmk_aux]

theorem def_casesThm {name : Name} (hk : Gen.auxName? (name.str "eq") = some name) (Γ : List Sh) (l r S : Sh)
    (rhs : Expr) : ∃ y, thmRK (casesThm name Γ l r S rhs) = some y ∧
      (name, Gen.lamV ((Γ.map trS).reverse ++ [PTe (trS l) (trS r)]) (caseBody (trS l) (trS r) (trS S) rhs))
        ∈ defsOf y.toG := by
  have hk' : Gen.auxName? (casesThm name Γ l r S rhs).n = some name := hk
  have hp : (Gen.lastArg (casesThm name Γ l r S rhs).lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
    show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
      Gen.pmkArgs? = _
    rw [apps_snoc]; rfl
  have hT : (casesThm name Γ l r S rhs).Ts = (Γ.map trS).reverse ++ [trS l, trS r] := by
    simp [casesThm, List.map_cons, List.reverse_cons]
  have htake : (casesThm name Γ l r S rhs).Ts.take ((casesThm name Γ l r S rhs).Ts.length - 2) =
      (Γ.map trS).reverse := by rw [hT]; simp
  refine ⟨.cs ((Γ.map trS).reverse) (trS l) (trS r) (trS S) rhs (inhE (trS l)) (inhE (trS r)) name
    (casesThm name Γ l r S rhs).n (.regular 1), ?_, by simp [RK.toG, defsOf]⟩
  unfold thmRK; rw [hk']; simp only; rw [hp]; simp only; rw [htake]; rfl

/-- **every aux record `auxRecs` names is the def of a record of `auxEqs`** (under `AT`) -/
theorem auxRecs_defs (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), AT sig kf Γ x → ∀ p ∈ auxRecs sig kf d i Γ x,
      ∃ t ∈ auxEqs sig kf d i Γ x, ∃ y, thmRK t = some y ∧ p ∈ defsOf y.toG := by
  intro i Γ x
  induction i, Γ, x using auxRecs.induct sig kf with
  | case1 i Γ nd T v b sv hsv ihv ihb =>
    intro hA p hp
    simp only [AT, hsv] at hA
    obtain ⟨hb, hAv, hAb⟩ := hA
    obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp hb
    rw [auxRecs, hsv] at hp; simp only at hp
    rw [auxEqs, hsv]; simp only; rw [hsb]; simp only
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨y, hy, hm⟩ := def_auxThm (kname_aux d i) (sv :: Γ) sb (N d (i + 1 + size T + size v) (sv :: Γ) b)
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, y, hy, hm⟩
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, y, hy, hm⟩ := ihv hAv p hp
      exact ⟨t, List.mem_append_left _ ht, y, hy, hm⟩
    · obtain ⟨t, ht, y, hy, hm⟩ := ihb hAb p hp
      exact ⟨t, List.mem_append_right _ (List.mem_cons_of_mem _ ht), y, hy, hm⟩
  | case2 i Γ nd T v b hsv =>
    intro _ p hp; rw [auxRecs, hsv] at hp; simp at hp
  | case3 i Γ ls A B Mo v T1 T2 body l r hv sb hb ihv ihb =>
    intro hA p hp
    simp only [AT, hv] at hA
    obtain ⟨-, hAv, hAb⟩ := hA
    rw [auxRecs, hv] at hp; simp only at hp; rw [hb] at hp; simp only at hp
    rw [auxEqs, hv]; simp only; rw [hb]; simp only
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨y, hy, hm⟩ := def_casesThm (kname_aux d i) Γ l r sb (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body)
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, y, hy, hm⟩
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, y, hy, hm⟩ := ihv hAv p hp
      exact ⟨t, List.mem_append_left _ ht, y, hy, hm⟩
    · obtain ⟨t, ht, y, hy, hm⟩ := ihb hAb p hp
      exact ⟨t, List.mem_append_right _ (List.mem_cons_of_mem _ ht), y, hy, hm⟩
  | case4 i Γ ls A B Mo v T1 T2 body l r hv hb =>
    intro hA p hp
    simp only [AT, hv, hb] at hA
    exact absurd hA.1 (by simp)
  | case5 i Γ ls A B Mo v T1 T2 body hv =>
    intro _ p hp
    rw [auxRecs] at hp
    split at hp
    · rename_i l r h; exact (hv l r h).elim
    · simp at hp
  | case6 i Γ ls T c dd tt f ihc iht ihf =>
    intro hA p hp
    simp only [AT] at hA
    obtain ⟨hst, hAc, hAt, hAf⟩ := hA
    obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp hst
    rw [auxRecs] at hp
    rw [auxEqs, hs0]; simp only
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | rfl | (hp | hp) | hp
    · obtain ⟨y, hy, hm⟩ := def_auxThm (kbname_aux d i true) Γ s0
        (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ tt)
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, y, hy, hm⟩
    · obtain ⟨y, hy, hm⟩ := def_auxThm (kbname_aux d i false) Γ s0
        (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) tt)) Γ f)
      exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), y, hy, hm⟩
    · obtain ⟨t, ht, y, hy, hm⟩ := ihc hAc p hp
      exact ⟨t, List.mem_append_left _ ht, y, hy, hm⟩
    · obtain ⟨t, ht, y, hy, hm⟩ := iht hAt p hp
      exact ⟨t, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ ht)))), y, hy, hm⟩
    · obtain ⟨t, ht, y, hy, hm⟩ := ihf hAf p hp
      exact ⟨t, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ ht))), y, hy, hm⟩
  | case7 i Γ f a hnc hni ihf iha =>
    intro hA p hp
    have hA' : AT sig kf Γ f ∧ AT sig kf Γ a := by
      rw [AT] at hA <;> first | exact hA | assumption
    rw [auxRecs] at hp
    · rw [auxEqs] <;> try assumption
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨t, ht, y, hy, hm⟩ := ihf hA'.1 p hp
        exact ⟨t, List.mem_append_left _ ht, y, hy, hm⟩
      · obtain ⟨t, ht, y, hy, hm⟩ := iha hA'.2 p hp
        exact ⟨t, List.mem_append_right _ ht, y, hy, hm⟩
    all_goals assumption
  | case8 x i Γ h1 h2 h3 h4 =>
    intro _ p hp
    rw [auxRecs] at hp <;> first | (simp at hp) | assumption

/-! ## `pdB`'s aux-def conjunct for a plain program def -/

def IsAux' (d : Name) (i m : Nat) (n : Name) : Prop :=
  ∃ j, i ≤ j ∧ j < i + m ∧ (n = kname d j ∨ n = kbname d j true ∨ n = kbname d j false)

/-- the aux records of a subterm at position `i` are named at positions in `[i, i + size x)` -/
theorem auxRecs_keys' (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ p ∈ auxRecs sig kf d i Γ x, IsAux' d i (size x) p.1
  | _, _, .bv _, _, h | _, _, .c _ _, _, h | _, _, .nat _, _, h | _, _, .lam _ _, _, h
  | _, _, .pi _ _, _, h => by simp [auxRecs] at h
  | i, Γ, .lt bb t v b, p, h => by
    simp only [auxRecs] at h
    split at h
    · simp only [List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact ⟨i, Nat.le_refl _, by simp [size], .inl rfl⟩
      · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ v p h
        exact ⟨j, by omega, by simp [size]; omega, h3⟩
      · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ _ b p h
        exact ⟨j, by omega, by simp [size]; omega, h3⟩
    · simp at h
  | i, Γ, .app f a, p, h => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [auxRecs.eq_4 _ _ _ _ _ _ _ hc hi] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ f p h
          exact ⟨j, by omega, by simp [size]; omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ a p h
          exact ⟨j, by omega, by simp [size]; omega, h3⟩
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, dd, t, hf, -⟩ := hi; subst hf
        rw [auxRecs.eq_3] at h
        simp only [List.mem_cons, List.mem_append] at h
        rcases h with rfl | rfl | (h | h) | h
        · exact ⟨i, Nat.le_refl _, by simp [size], .inr (.inl rfl)⟩
        · exact ⟨i, Nat.le_refl _, by simp [size], .inr (.inr rfl)⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ c p h
          exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ t p h
          exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ a p h
          exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
    · simp only [Classical.not_forall] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha', -⟩ := hc; subst hf ha'
      rw [auxRecs.eq_2] at h
      split at h
      · split at h
        · simp only [List.mem_cons, List.mem_append] at h
          rcases h with rfl | h | h
          · exact ⟨i, Nat.le_refl _, by simp [size], .inl rfl⟩
          · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ Γ v p h
            exact ⟨j, by simp only [size] at h1 h2 ⊢; omega, by simp only [size] at h1 h2 ⊢; omega, h3⟩
          · obtain ⟨j, h1, h2, h3⟩ := auxRecs_keys' sig kf d _ _ b p h
            exact ⟨j, by simp only [size, casesBodyPos] at h1 h2 ⊢; omega,
              by simp only [size, casesBodyPos] at h1 h2 ⊢; omega, h3⟩
        · simp at h
      · simp at h

theorem dfold_elems' : ∀ (xs acc : List RK), ∀ y ∈ xs.foldl dstep acc, y ∈ acc ∨ y ∈ xs
  | [], _, _, h => .inl h
  | x :: xs, acc, y, h => by
    simp only [List.foldl_cons] at h
    rcases dfold_elems' xs _ y h with h | h
    · unfold dstep at h; split at h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp at h; exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)



theorem lookup_some_of_mem {k : Name} : ∀ {L : List (Name × Head)} {h : Head}, (k, h) ∈ L → ∃ h', L.lookup k = some h' ∧ (k, h') ∈ L
  | [], _, hm => by simp at hm
  | (k', h0) :: L, h, hm => by
    by_cases e : k = k'
    · subst e; exact ⟨h0, by simp [List.lookup], List.mem_cons_self⟩
    · have hm' : (k, h) ∈ L := by
        rcases List.mem_cons.mp hm with h1 | h1
        · simp at h1; exact absurd h1.1 e
        · exact h1
      obtain ⟨h', hl, hm''⟩ := lookup_some_of_mem hm'
      refine ⟨h', ?_, List.mem_cons_of_mem _ hm''⟩
      simp only [List.lookup]
      have : (k == k') = false := by simp [e]
      rw [this]; exact hl

theorem auxHead_some {t : Thm} {k : Name} (h : Gen.auxName? t.n = some k) :
    ∃ hd : Head, Gen.auxHead t = some (k, hd) ∧ hd.ps = [] := by
  unfold Gen.auxHead; rw [h]; simp only [Option.bind_eq_bind, Option.bind_some]
  split <;> exact ⟨_, rfl, rfl⟩

theorem progHeads_ps {kf : Nat} {o : List (String × X × X)} : ∀ p ∈ Gen.progHeadsF kf o, p.2.ps = [] := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨e, -, hpe⟩ := List.mem_filterMap.mp hp
    cases hs : sigTy e.2.1 with
    | none => simp [hs] at hpe
    | some q =>
      simp only [hs, Option.map_some, Option.some.injEq] at hpe
      rw [← hpe]
  · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
    obtain ⟨hd, h1, h2⟩ := auxHead_some (auxHead_name ht)
    rw [h1] at ht; simp only [Option.some.injEq] at ht; rw [← ht]; exact h2

theorem fragPre_noaux : (Gen.fragPre ++ deqHeads).all (fun q => !isAuxName q.1) = true := by decide +kernel

theorem isAux_of_IsAux {d : Name} {i m : Nat} {k : Name} (h : IsAux' d i m k) : isAuxName k = true := by
  obtain ⟨j, -, -, h⟩ := h
  rcases h with rfl | rfl | rfl <;> simp [isAuxName, kname, kbname]

theorem isAux_ne {d : Name} {i m : Nat} {k : Name} (h : IsAux' d i m k) : k ≠ d := by
  obtain ⟨j, -, -, h⟩ := h
  rcases h with rfl | rfl | rfl <;>
  · intro e; have := congrArg sizeOf e; simp [kname, kbname] at this; omega

/-- **the aux-def conjunct of `pdB`** for a plain def of the program, at the full table -/
theorem haux_plain (kf : Nat) (o : List (String × X × X)) {n : String} {ty val : X} (he : (n, ty, val) ∈ o)
    {ps : List Sh} {res : Sh} {b : X} (hs : sigTy ty = some (ps, res)) (hb : strip ps.length val = some b)
    (hnc : GenR.noNC b = true)
    (hdr : defRecs (sigOf o) kf (n, ty, val) = (auxEqs (sigOf o) kf (trName n) 0 ps.reverse b).filterMap itRK ++
      (auxEqs (sigOf o) kf (trName n) 0 ps.reverse b).reverse.filterMap thmRK ++
      [.pd ps res b (trName n) ((trName n).str "eq") (.regular 1)])
    (hAT : AT (sigOf o) kf ps.reverse b) :
    (auxRecs (sigOf o) kf (trName n) 0 ps.reverse b).all (fun p => p.1 != trName n &&
      (match closeTab (Gen.progHeadsF kf o) p.1 with | some h => h.ps.isEmpty | none => false) &&
      (groupsOf kf o).any (fun g => (defsOf g).contains p)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hkey := auxRecs_keys' (sigOf o) kf (trName n) 0 ps.reverse b p hp
  obtain ⟨t, ht, y, hy, hm⟩ := auxRecs_defs (sigOf o) kf (trName n) 0 ps.reverse b hAT p hp
  have hyR : y ∈ o.flatMap (defRecs (sigOf o) kf) :=
    List.mem_flatMap.mpr ⟨_, he, by rw [hdr]; exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hy⟩))⟩
  obtain ⟨g, hg, hgy⟩ := gen_mem hyR
  -- `p.1` is `t`'s aux name
  obtain ⟨k, hk, -⟩ := thmRK_key' hy
  have hpk : p.1 = k := by
    unfold thmRK at hy; rw [hk] at hy; simp only at hy
    split at hy <;> (cases hy; simp [RK.toG, defsOf] at hm; rw [hm])
  obtain ⟨hd, hhd, hps⟩ := auxHead_some hk
  have htA : t ∈ allEqs kf o :=
    List.mem_flatMap.mpr ⟨_, he, (GenCases.defEqs_plain (k := kf) (sig := sigOf o) hs hb hnc).2 t ht⟩
  have hph : (k, hd) ∈ Gen.progHeadsF kf o := List.mem_append_right _ (List.mem_filterMap.mpr ⟨t, htA, hhd⟩)
  have hpre : (Gen.fragPre ++ deqHeads).lookup k = none := by
    apply Gen.lookup_none_of
    intro q hq e
    have := List.all_eq_true.mp fragPre_noaux q hq
    rw [e, ← hpk, isAux_of_IsAux hkey] at this; cases this
  obtain ⟨h', hl, hm'⟩ := lookup_some_of_mem hph
  have htab : closeTab (Gen.progHeadsF kf o) p.1 = some h' := by
    show (closeTabL _).lookup p.1 = _
    rw [hpk, closeTabL, Gen.lookup_append_none _ hpre, hl]
  have hps' : h'.ps = [] := progHeads_ps _ hm'
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, htab, hps', List.isEmpty_nil, and_true]
  refine ⟨isAux_ne hkey, List.any_eq_true.mpr ⟨g, hg, ?_⟩⟩
  rw [hgy]; exact List.contains_iff_mem.mpr hm

/-! ## the program's `.pd` records -/

theorem itRK_not_pd {t : Thm} {ps res b n en hint} : itRK t ≠ some (.pd ps res b n en hint) := by
  unfold itRK; split
  · split <;> simp
  · simp

theorem thmRK_not_pd {t : Thm} {ps res b n en hint} : thmRK t ≠ some (.pd ps res b n en hint) := by
  unfold thmRK; split
  · simp
  · split <;> simp

/-- a `.pd` record comes from a plain def, with the def's name -/
theorem pd_origin (sig : String → Option (List Sh × Sh)) (kf : Nat) (n : String) (ty val : X)
    {ps : List Sh} {res : Sh} {b : X} {nn en : Name} {hint : ReducibilityHint}
    (hx : RK.pd ps res b nn en hint ∈ defRecs sig kf (n, ty, val)) :
    nn = trName n ∧ en = (trName n).str "eq" ∧ sigTy ty = some (ps, res) ∧ strip ps.length val = some b ∧
      (∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) ∧
      defRecs sig kf (n, ty, val) = (auxEqs sig kf (trName n) 0 ps.reverse b).filterMap itRK ++
        (auxEqs sig kf (trName n) 0 ps.reverse b).reverse.filterMap thmRK ++
        [.pd ps res b (trName n) ((trName n).str "eq") (.regular 1)] := by
  have hx' := hx
  unfold defRecs at hx'
  simp only at hx'
  cases hs : sigTy ty with
  | none => rw [hs] at hx'; simp at hx'
  | some p =>
    obtain ⟨ps0, res0⟩ := p
    rw [hs] at hx'; simp only at hx'
    cases hb : strip ps0.length val with
    | none => rw [hb] at hx'; simp at hx'
    | some b0 =>
      rw [hb] at hx'; simp only at hx'
      by_cases hl : ∃ ls Mo fi z T s, b0 = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)
      · exfalso
        obtain ⟨ls, Mo, fi, z, T, s, rfl⟩ := hl
        simp only at hx'
        split at hx'
        · simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx'
          rcases hx' with (⟨t, -, ht⟩ | ⟨t, -, ht⟩) | h
          · exact itRK_not_pd ht
          · exact thmRK_not_pd ht
          · cases h
        · simp at hx'
      · have hl' : ∀ ls Mo fi z T s, b0 ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) :=
          fun ls Mo fi z T s e => hl ⟨ls, Mo, fi, z, T, s, e⟩
        have hdr : defRecs sig kf (n, ty, val) = (auxEqs sig kf (trName n) 0 ps0.reverse b0).filterMap itRK ++
            (auxEqs sig kf (trName n) 0 ps0.reverse b0).reverse.filterMap thmRK ++
            [.pd ps0 res0 b0 (trName n) ((trName n).str "eq") (.regular 1)] := by
          unfold defRecs; simp only [hs, hb]
          try (split <;> first | exact absurd rfl (hl' _ _ _ _ _ _) | rfl)
        rw [hdr] at hx
        simp only [List.mem_append, List.mem_filterMap, List.mem_singleton] at hx
        rcases hx with (⟨t, -, ht⟩ | ⟨t, -, ht⟩) | h
        · exact (itRK_not_pd ht).elim
        · exact (thmRK_not_pd ht).elim
        · simp only [RK.pd.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl, hb, hl', hdr⟩

/-- **every `.pd` record of the program passes `pdB` at the full table**, from per-def facts: `nok`, the N-form's
`tyOk` and scoping (EXPR-1's `inferN`/`XOK`, NOK-COMPLETE's `nok_plain`), `AT`, and the fuel bounds -/
theorem kindB_pd (K kf : Nat) (o : List (String × X × X)) (hcl : (recNames (groupsOf kf o)).all closeName = true)
    (hK : 13 ≤ K)
    (hdef : ∀ (n : String) (ty val : X) (ps : List Sh) (res : Sh) (b : X), (n, ty, val) ∈ o →
      sigTy ty = some (ps, res) → strip ps.length val = some b →
      (∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s)) →
      GenR.noNC b = true ∧ AT (sigOf o) kf ps.reverse b ∧ (∀ s ∈ res :: ps, 3 * pc s + 4 ≤ K) ∧
      nok (sigOf o) kf K (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs (trName n) 0 ps.reverse b = true ∧
      tyOk (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs (ps.reverse.map trS) K (N (trName n) 0 ps.reverse b)
        (trS res) = true ∧
      EngineLam.wfk ps.length (tr b) = true ∧ EngineLam.wfk ps.length (N (trName n) 0 ps.reverse b) = true) :
    ∀ ps res b nn en hint, RK.pd ps res b nn en hint ∈ genClose kf o →
      kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) (.pd ps res b nn en hint)
        = true := by
  intro ps res b nn en hint hx
  have hxG : RK.pd ps res b nn en hint ∈ o.flatMap (defRecs (sigOf o) kf) := by
    rcases dfold_elems' _ [] _ hx with h | h
    · simp at h
    · exact h
  obtain ⟨⟨n, ty, val⟩, he, hxe⟩ := List.mem_flatMap.mp hxG
  obtain ⟨rfl, rfl, hs, hb, hl, hdr⟩ := pd_origin (sigOf o) kf n ty val hxe
  obtain ⟨hnc, hAT, hKs, hnok, hty, hwb, hwN⟩ := hdef n ty val ps res b he hs hb hl
  have hnames : ∀ m ∈ gNames (RK.pd ps res b (trName n) ((trName n).str "eq") hint).toG, closeName m = true :=
    fun m hm => List.all_eq_true.mp hcl m (gen_names hxG m hm)
  have hn : closeName (trName n) = true := hnames _ (by simp [RK.toG, gNames, Ent.name])
  have hn' : closeName ((trName n).str "eq") = true := hnames _ (by simp [RK.toG, gNames, Ent.name])
  exact pdB_full (Gen.progHeadsF kf o) (groupsOf kf o) K (sigOf o) kf ps res b (trName n) hn hn' hK hKs hnok
    (haux_plain kf o he hs hb hnc hdr hAT) hty hwb hwN

end Bridge.Close
