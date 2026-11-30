/- Bridge.Close.FullPdIt (PROGCK-ALT-A): the `.it` and `.pd` kinds of `FullOk` (`kindB` at the FULL program table).
* `.it s`: `itB` at `closeTab`, from `itB_tab` (fuel `itBound`).
* `.pd`: WIP. -/
import Bridge.Close.ProgCkSplit
import Bridge.Close.ItTab
import Bridge.Close.NGood
import Bridge.Close.ItClosed
import Bridge.GenScope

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

end Bridge.Close
