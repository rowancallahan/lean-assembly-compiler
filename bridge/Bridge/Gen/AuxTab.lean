/- Bridge.Gen.AuxTab: with position names, the program-head table returns every aux def's own head, for EVERY
program with distinct dot-free def names (as `emitXs` accepts): no aux name is a prelude or def name, and the aux
names are pairwise distinct (`GenNorm.allNames_nodup`). Hence `kbOkB` holds for every such program. -/
import Bridge.Gen.Frag

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem lookup_none_of {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α}, (∀ p ∈ l, p.1 ≠ a) → l.lookup a = none
  | [], _, _ => rfl
  | (a', b') :: l, a, h => by
    have h1 : a ≠ a' := fun e => h (a', b') (by simp) e.symm
    simp only [List.lookup, beq_false_of_ne h1]
    exact lookup_none_of fun p hp => h p (by simp [hp])

/-- no prelude head is named like an aux def -/
theorem fragPre_noAux : fragPre.all (fun p => !isAuxName p.1) = true := by decide

theorem auxHead_name {t : Thm} {n : Name} {h : Head} (ht : auxHead t = some (n, h)) : auxName? t.n = some n := by
  unfold auxHead at ht
  cases hn : auxName? t.n with
  | none => simp [hn] at ht
  | some k =>
    simp only [hn, Option.bind_eq_bind, Option.bind_some] at ht
    split at ht <;> (cases ht; rfl)

theorem auxHead_isSome {t : Thm} {n : Name} (hn : auxName? t.n = some n) : ∃ h, auxHead t = some (n, h) := by
  unfold auxHead
  simp only [hn, Option.bind_eq_bind, Option.bind_some]
  split <;> exact ⟨_, rfl⟩

theorem isAux_of {t : Thm} {n : Name} (hn : auxName? t.n = some n) : isAuxName n = true := by
  unfold auxName? auxNameOf? at hn
  split at hn
  · split at hn
    · cases hn; assumption
    · cases hn
  · cases hn

/-- the aux-head keys are the aux names -/
theorem auxKeys (l : List Thm) : (l.filterMap auxHead).map Prod.fst = AN l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.filterMap_cons, AN] at ih ⊢
    cases hn : auxName? t.n with
    | none =>
      have : auxHead t = none := by
        cases ha : auxHead t with
        | none => rfl
        | some p => obtain ⟨n, h⟩ := p; rw [auxHead_name ha] at hn; cases hn
      have hn' : auxNameOf? t.n = none := hn
      simp only [this, hn']; exact ih
    | some n =>
      obtain ⟨h, ha⟩ := auxHead_isSome hn
      have hn' : auxNameOf? t.n = some n := hn
      simp only [ha, hn', List.map_cons]; rw [ih]

/-- **the table returns each aux def's own head** -/
theorem fragTab_aux {kf : Nat} {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup)
    (hinj : ∀ a ∈ o, ∀ b ∈ o, trName a.1 = trName b.1 → a.1 = b.1)
    (hAux : ∀ e ∈ o, isAuxName (trName e.1) = false) :
    ∀ t ∈ allEqs kf o, ∀ n h, auxHead t = some (n, h) → fragTab (progHeadsF kf o) n = some h := by
  intro t ht n h hh
  have hA := isAux_of (auxHead_name hh)
  unfold fragTab fragTabL progHeadsF
  rw [GenNorm.lookup_append_none (lookup_none_of fun p hp e => by
        have := List.all_eq_true.1 fragPre_noAux p hp; subst e; simp [hA] at this),
      GenNorm.lookup_append_none (lookup_none_of fun p hp e => by
        obtain ⟨x, hx, hpx⟩ := List.mem_filterMap.1 hp
        cases hs : sigTy x.2.1 with
        | none => simp [hs] at hpx
        | some q =>
          simp only [hs, Option.map_some, Option.some.injEq] at hpx
          subst hpx; subst e
          rw [hAux x hx] at hA; cases hA)]
  refine GenNorm.lookup_of_nodup ?_ (List.mem_filterMap.2 ⟨t, ht, hh⟩)
  rw [auxKeys]; exact allNames_nodup' kf o hnd hinj hAux

theorem lastArg_bvarsE' (k : Name) : ∀ n, lastArg (Engine.apps (.const k []) (bvarsE n)) = none ∨
    lastArg (Engine.apps (.const k []) (bvarsE n)) = some (.bvar 0)
  | 0 => .inl rfl
  | n + 1 => by
    right
    suffices ∀ (m : Nat) (g : Expr), lastArg (Engine.apps g (bvarsE (m + 1))) = some (.bvar 0) from this n _
    intro m
    induction m with
    | zero => intro g; rfl
    | succ m ih => intro g; exact ih (.app g (.bvar (m + 1)))

/-- a branch aux equation's lhs ends in no `Prod.mk` (it is `kb env`) -/
def KbLhs (t : Thm) : Prop := ∀ n, auxNameOf? t.n = some n → GenIte.isKb n = true → (lastArg t.lhs).bind pmkArgs? = none

theorem kbLhs_auxThm (k : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : KbLhs (auxThm k Ts S rhs) := by
  intro n _ _
  show (lastArg (Engine.apps (.const k []) (bvarsE Ts.length))).bind pmkArgs? = none
  rcases lastArg_bvarsE' k Ts.length with h | h <;> rw [h] <;> rfl

theorem kbLhs_cases (d : Name) (i : Nat) (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    KbLhs (casesThm (kname d i) Γ l r S rhs) := by
  intro n hn hk
  have : n = kname d i := by
    have := auxName_kname d i; simp only [casesThm] at hn; rw [this] at hn; cases hn; rfl
  subst this; simp [GenIte.isKb, kname] at hk

theorem kbLhs_ite (s : Sh) : ∀ t ∈ iteThms s, KbLhs t := by
  intro t ht n hn
  have : AN (iteThms s) = [] := AN_iteThms s
  have hm : n ∈ AN (iteThms s) := List.mem_filterMap.2 ⟨t, ht, hn⟩
  rw [this] at hm; cases hm

theorem kbLhs_auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) :
    ∀ (i : Nat) (Γ : List Sh) (x : X), ∀ t ∈ auxEqs sig k d i Γ x, KbLhs t := by
  intro i Γ x
  induction i, Γ, x using auxEqs.induct with
  | case1 i Γ nd t v b ihv ihb =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihv u hu
    · split at hu
      · split at hu
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact kbLhs_auxThm _ _ _ _
          · exact ihb _ u hu
        · cases hu
      · cases hu
  | case2 i Γ ls A B Mo v T1 T2 body ihv ihb =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihv u hu
    · split at hu
      · split at hu
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact kbLhs_cases _ _ _ _ _ _ _
          · exact ihb _ _ u hu
        · cases hu
      · cases hu
  | case3 i Γ ls T c dd t f ihc iht ihf =>
    intro u hu; simp only [auxEqs] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihc u hu
    · split at hu
      · simp only [List.mem_cons, List.mem_append, or_assoc] at hu
        rcases hu with h | h | h | h | h
        · subst h; exact kbLhs_auxThm _ _ _ _
        · subst h; exact kbLhs_auxThm _ _ _ _
        · exact kbLhs_ite _ u h
        · exact iht u h
        · exact ihf u h
      · cases hu
  | case4 i Γ f a h1 h2 ihf iha =>
    intro u hu; rw [auxEqs.eq_4 _ _ _ _ _ f a h1 h2] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ihf u hu
    · exact iha u hu
  | case5 x i Γ h1 h2 h3 h4 =>
    intro u hu; rw [auxEqs.eq_5 _ _ _ _ _ _ h1 h2 h3 h4] at hu; cases hu

theorem kbLhs_defEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X)
    (hA : isAuxName (trName e.1) = false) : ∀ t ∈ defEqs sig k e, KbLhs t := by
  obtain ⟨n, ty, val⟩ := e
  intro t ht
  unfold defEqs at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
    · split at ht
      · split at ht
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append, or_assoc] at ht
          rcases ht with rfl | rfl | ht | ht
          · intro m hm; simp [auxNameOf?, auxName_str] at hm
          · intro m hm; simp [auxNameOf?, auxName_str] at hm
          · exact kbLhs_auxEqs sig k _ _ _ _ t ht
          · exact kbLhs_auxEqs sig k _ _ _ _ t ht
        · cases ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · intro m hm; simp [auxName_notAux hA] at hm
        · exact kbLhs_auxEqs sig k _ _ _ _ t ht

/-- **`kbOkB` for every program** with distinct dot-free def names -/
theorem kbOk_all {kf : Nat} {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup)
    (hinj : ∀ a ∈ o, ∀ b ∈ o, trName a.1 = trName b.1 → a.1 = b.1)
    (hAux : ∀ e ∈ o, isAuxName (trName e.1) = false) : kbOkB (fragTab (progHeadsF kf o)) (allEqs kf o) = true := by
  unfold kbOkB
  refine List.all_eq_true.2 fun t ht => ?_
  split
  · rename_i n hn
    cases hk : GenIte.isKb n
    · rfl
    · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
      have hA : isAuxName n = true := by
        unfold GenIte.isKb at hk; split at hk
        · simp only [isAuxName, Bool.or_eq_true, beq_iff_eq] at hk ⊢; rcases hk with h | h <;> simp [h]
        · cases hk
      have hnm : auxName? t.n = some n := by
        show auxNameOf? t.n = some n; rw [hn]; simp [auxNameOf?, hA]
      obtain ⟨h, hh⟩ := auxHead_isSome hnm
      have hkb : KbLhs t := by
        obtain ⟨e, he, ht'⟩ := List.mem_flatMap.1 ht
        exact kbLhs_defEqs _ kf e (hAux e he) t ht'
      have h0 := hkb n hnm hk
      unfold auxHead at hh
      simp only [hnm, Option.bind_eq_bind, Option.bind_some, h0] at hh
      cases hh
      exact fragTab_aux hnd hinj hAux t ht n _ (by unfold auxHead; simp only [hnm, Option.bind_eq_bind, Option.bind_some, h0])
  · rfl

end Bridge.Gen
