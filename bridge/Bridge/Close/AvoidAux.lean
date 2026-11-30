/- Bridge.Close.AvoidAux (PROGCK-ALT-C): within one def, an aux equation's right side avoids the records of every
aux equation at or before it in `auxEqs` order (i.e. at or after it in the record order, which reverses `auxEqs`). -/
import Bridge.Close.AvoidOrd
import Bridge.Close.AvoidRhs

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- `t'`'s records avoid `t`'s right side -/
def RA (t' t : Thm) : Prop := auxNameOf? t'.n ≠ none → auxNameOf? t.n ≠ none → avoidC (recL t') t.rhs = true

def PW (l : List Thm) : Prop := l.Pairwise RA ∧ ∀ t ∈ l, RA t t

theorem PW.nil : PW [] := ⟨List.Pairwise.nil, fun _ h => by cases h⟩

theorem PW.append {A B : List Thm} (h1 : PW A) (h2 : PW B) (hc : ∀ t' ∈ A, ∀ t ∈ B, RA t' t) : PW (A ++ B) :=
  ⟨List.pairwise_append.mpr ⟨h1.1, h2.1, hc⟩, fun t ht => (List.mem_append.mp ht).elim (h1.2 t) (h2.2 t)⟩

theorem PW.cons {t : Thm} {B : List Thm} (h1 : RA t t) (h2 : PW B) (hc : ∀ t' ∈ B, RA t t') : PW (t :: B) :=
  ⟨List.pairwise_cons.mpr ⟨hc, h2.1⟩, fun t' ht => (List.mem_cons.mp ht).elim (fun e => e ▸ h1) (h2.2 t')⟩

/-- every aux right side of `B` is a normal form at a position `≥ b` of a term with no aux-shaped constants -/
def RhsFrom (d : Name) (b : Nat) (B : List Thm) : Prop :=
  ∀ t ∈ B, auxNameOf? t.n ≠ none → ∃ q Γ' y, t.rhs = N d q Γ' y ∧ b ≤ q ∧ avoidX auxLike y = true

theorem RhsFrom.append {d : Name} {b : Nat} {A B : List Thm} (h1 : RhsFrom d b A) (h2 : RhsFrom d b B) :
    RhsFrom d b (A ++ B) := fun t ht => (List.mem_append.mp ht).elim (h1 t) (h2 t)

theorem rhsFrom_auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) {i b : Nat} {Γ : List Sh} {x : X}
    (hb : b ≤ i) (hx : avoidX auxLike x = true) : RhsFrom d b (auxEqs sig k d i Γ x) := fun t ht hn => by
  obtain ⟨q, Γ', y, e, hq, -, hy⟩ := auxEqs_rhs sig k d i Γ x t ht hn
  exact ⟨q, Γ', y, e, by omega, hy _ hx⟩

/-- **the cross condition**: records at positions `< b` avoid right sides at positions `≥ b` -/
theorem cross {d : Name} {a b : Nat} {A B : List Thm} (hA : InRange d a b (AN A)) (hB : RhsFrom d b B) :
    ∀ t' ∈ A, ∀ t ∈ B, RA t' t := by
  intro t' ht' t ht h' h
  obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp h'
  obtain ⟨q, Γ', y, e, hq, hy⟩ := hB t ht h
  obtain ⟨j, -, hj, hJ⟩ := hA a' (List.mem_filterMap.mpr ⟨t', ht', ha'⟩)
  rw [e]
  exact rec_avoid ha' hJ (by omega) hy

theorem iteThms_none {s : Sh} : ∀ t ∈ iteThms s, auxNameOf? t.n = none := by
  intro t ht
  simp only [iteThms, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact auxName_str (shN_ne_eq s)

theorem PW.none : ∀ {l : List Thm}, (∀ t ∈ l, auxNameOf? t.n = none) → PW l
  | [], _ => PW.nil
  | t :: _, h => PW.cons (fun h' => absurd (h t List.mem_cons_self) h') (PW.none fun u hu => h u (List.mem_cons_of_mem _ hu))
      fun _ _ h' => absurd (h t List.mem_cons_self) h'

/-- the aux names of `A` lie at positions `< b` -/
def NamesBelow (d : Name) (b : Nat) (A : List Thm) : Prop :=
  ∀ t' ∈ A, ∀ a, auxNameOf? t'.n = some a → ∃ j, j < b ∧ IsAt d j a

theorem NamesBelow.of_range {d : Name} {a b : Nat} {A : List Thm} (h : InRange d a b (AN A)) : NamesBelow d b A :=
  fun t' ht' a' ha' => by
    obtain ⟨j, -, hj, hJ⟩ := h a' (List.mem_filterMap.mpr ⟨t', ht', ha'⟩)
    exact ⟨j, hj, hJ⟩

theorem NamesBelow.append {d : Name} {b : Nat} {A B : List Thm} (h1 : NamesBelow d b A) (h2 : NamesBelow d b B) :
    NamesBelow d b (A ++ B) := fun t ht => (List.mem_append.mp ht).elim (h1 t) (h2 t)

theorem NamesBelow.none {d : Name} {b : Nat} {A : List Thm} (h : ∀ t ∈ A, auxNameOf? t.n = none) :
    NamesBelow d b A := fun t ht a ha => by rw [h t ht] at ha; cases ha

theorem NamesBelow.mono {d : Name} {b b' : Nat} {A : List Thm} (h : NamesBelow d b A) (hb : b ≤ b') :
    NamesBelow d b' A := fun t ht a ha => let ⟨j, hj, hJ⟩ := h t ht a ha; ⟨j, by omega, hJ⟩

theorem crossB {d : Name} {b : Nat} {A B : List Thm} (hA : NamesBelow d b A) (hB : RhsFrom d b B) :
    ∀ t' ∈ A, ∀ t ∈ B, RA t' t := by
  intro t' ht' t ht h' h
  obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp h'
  obtain ⟨q, Γ', y, e, hq, hy⟩ := hB t ht h
  obtain ⟨j, hj, hJ⟩ := hA t' ht' a' ha'
  rw [e]
  exact rec_avoid ha' hJ (by omega) hy

theorem RhsFrom.cons {d : Name} {b : Nat} {t : Thm} {B : List Thm}
    (h : ∃ q Γ' y, t.rhs = N d q Γ' y ∧ b ≤ q ∧ avoidX auxLike y = true) (hB : RhsFrom d b B) :
    RhsFrom d b (t :: B) := fun u hu hn => (List.mem_cons.mp hu).elim (fun e => e ▸ h) (fun m => hB u m hn)

theorem RhsFrom.none {d : Name} {b : Nat} {B : List Thm} (h : ∀ t ∈ B, auxNameOf? t.n = none) : RhsFrom d b B :=
  fun t ht hn => absurd (h t ht) hn

theorem selfRA {d : Name} {t : Thm} {a : Name} (ha : auxNameOf? t.n = some a) {j q : Nat} (hj : IsAt d j a)
    {Γ : List Sh} {y : X} (e : t.rhs = N d q Γ y) (hjq : j < q) (hy : avoidX auxLike y = true) : RA t t :=
  fun _ _ => e ▸ rec_avoid ha hj hjq hy

/-- **the order within a def**: in `auxEqs`, every aux right side avoids the records of the aux equations at or
before it -/
theorem auxEqs_ord (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), avoidX auxLike x = true → PW (auxEqs sig k d i Γ x) := by
  have hR : ∀ i Γ x, NamesBelow d (i + size x) (auxEqs sig k d i Γ x) := fun i Γ x =>
    NamesBelow.of_range (auxNames_spec sig k d i Γ x).2
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro hx
    simp only [avoidX, Bool.and_eq_true] at hx
    simp only [auxEqs]
    split
    · rename_i sv hv
      split
      · rename_i sb hb
        refine PW.append (ihv hx.1.2) (PW.cons (selfRA (auxName_kname d i) (isAt_kname d i) rfl (by omega) hx.2)
          (ihb sv hx.2) ?_) (crossB ((hR _ Γ v)) (RhsFrom.cons ⟨_, _, b, rfl, by omega, hx.2⟩
            (rhsFrom_auxEqs sig k d (by omega) hx.2)))
        exact fun u hu => crossB (A := [_]) (b := i + 1) (fun t' ht a ha => by
            simp only [List.mem_singleton] at ht; subst ht
            rw [show (auxThm (kname d i) (sv :: Γ) sb _).n = (kname d i).str "eq" from rfl, auxName_kname] at ha
            cases ha; exact ⟨i, by omega, isAt_kname d i⟩)
          (rhsFrom_auxEqs sig k d (by omega) hx.2) _ (List.mem_singleton_self _) u hu
      · simpa using ihv hx.1.2
    · simpa using ihv hx.1.2
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro hx
    simp only [avoidX, Bool.and_eq_true] at hx
    simp only [auxEqs]
    split
    · rename_i l r hv
      split
      · rename_i sb hb
        refine PW.append (ihv hx.1.2) (PW.cons (selfRA (auxName_kname d i) (isAt_kname d i) rfl
          (by simp [casesBodyPos]; omega) hx.2.2.2) (ihb l r hx.2.2.2) ?_)
          (crossB ((hR _ Γ v)) (RhsFrom.cons ⟨_, _, body, rfl, by simp [casesBodyPos, size]; omega, hx.2.2.2⟩
            (rhsFrom_auxEqs sig k d (by simp [casesBodyPos, size]; omega) hx.2.2.2)))
        exact fun u hu => crossB (A := [_]) (b := i + 1) (fun t' ht a ha => by
            simp only [List.mem_singleton] at ht; subst ht
            rw [show (casesThm (kname d i) Γ l r sb _).n = (kname d i).str "eq" from rfl, auxName_kname] at ha
            cases ha; exact ⟨i, by omega, isAt_kname d i⟩)
          (rhsFrom_auxEqs sig k d (by simp [casesBodyPos]; omega) hx.2.2.2) _ (List.mem_singleton_self _) u hu
      · simpa using ihv hx.1.2
    · simpa using ihv hx.1.2
  | case3 i Γ ls T c dd t f ihc ihd iht ihf =>
    intro hx
    simp only [avoidX, Bool.and_eq_true] at hx
    have hCD : PW (auxEqs sig k d (i + 4 + size (.app (.c "ite" ls) T)) Γ c ++
        auxEqs sig k d (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd) :=
      PW.append (ihc hx.1.1.1.2) (ihd hx.1.1.2)
        (crossB (hR _ Γ c) (rhsFrom_auxEqs sig k d (by simp [size]; omega) hx.1.1.2))
    simp only [auxEqs]
    split
    · rename_i s hs
      have hI : ∀ u ∈ iteThms s, auxNameOf? u.n = none := iteThms_none
      have hIT := PW.append (PW.none hI) (iht hx.1.2) (crossB (b := 0) (NamesBelow.none hI)
        (rhsFrom_auxEqs sig k d (Nat.zero_le _) hx.1.2))
      have hITF := PW.append hIT (ihf hx.2) (crossB
        ((NamesBelow.none hI).append ((hR _ Γ t).mono (by simp [size]; omega)))
        (rhsFrom_auxEqs sig k d (Nat.le_refl _) hx.2))
      have hrest := RhsFrom.append (RhsFrom.append (RhsFrom.none (b := i + 1) hI)
        (rhsFrom_auxEqs sig k d (i := i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) (Γ := Γ) (by omega)
          hx.1.2))
        (rhsFrom_auxEqs sig k d (i := i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) (Γ := Γ)
          (by omega) hx.2)
      have hkb : ∀ (tag : Bool) (q : Nat) (Γ' : List Sh) (S : Sh) (e : Expr), ∀ u ∈ [auxThm (kbname d i tag) Γ' S e],
          ∀ a, auxNameOf? u.n = some a → ∃ j, j < i + 1 ∧ IsAt d j a := fun tag q Γ' S e u hu a ha => by
        simp only [List.mem_singleton] at hu; subst hu
        rw [show (auxThm (kbname d i tag) Γ' S e).n = (kbname d i tag).str "eq" from rfl, auxName_kbname] at ha
        cases ha; exact ⟨i, by omega, isAt_kbname d i tag⟩
      refine PW.append hCD (PW.cons ?_ (PW.cons ?_ hITF ?_) ?_) ?_
      · exact selfRA (auxName_kbname d i true) (isAt_kbname d i true) rfl (by simp [size]; omega) hx.1.2
      · exact selfRA (auxName_kbname d i false) (isAt_kbname d i false) rfl (by simp [size]; omega) hx.2
      · exact fun u hu => crossB (hkb false 0 _ _ _) hrest _ List.mem_cons_self u hu
      · exact fun u hu => crossB (hkb true 0 _ _ _) (RhsFrom.cons ⟨_, _, f, rfl, by omega, hx.2⟩ hrest)
          _ List.mem_cons_self u hu
      · exact crossB (b := i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd))
          (((hR _ Γ c).mono (by simp [size]; omega)).append ((hR _ Γ dd).mono (by simp [size]; omega)))
          (RhsFrom.cons ⟨_, _, t, rfl, Nat.le_refl _, hx.1.2⟩ (RhsFrom.cons ⟨_, _, f, rfl, by simp [size]; omega, hx.2⟩
            (RhsFrom.append (RhsFrom.append (RhsFrom.none hI) (rhsFrom_auxEqs sig k d (Nat.le_refl _) hx.1.2))
              (rhsFrom_auxEqs sig k d (by simp [size]; omega) hx.2))))
    · simpa using hCD
  | case4 i Γ f a h1 h2 ihf iha =>
    intro hx
    simp only [avoidX, Bool.and_eq_true] at hx
    rw [auxEqs.eq_4 _ _ _ _ _ _ _ h1 h2]
    exact PW.append (ihf hx.1) (iha hx.2) (crossB (hR _ Γ f) (rhsFrom_auxEqs sig k d (by omega) hx.2))
  | case5 t i Γ h1 h2 h3 h4 =>
    intro _
    simp [auxEqs, PW.nil]

end Bridge.Close
