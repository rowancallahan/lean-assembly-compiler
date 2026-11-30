/- Bridge.Close.FullLpK (PROGCK-ALT-C): the `LpPartsK` conjuncts of a loop record's `lpB`: the succ arm's aux records
pass `kindB` at the table of the names before them inside the group (`allSufK`). From `kindB` at the full table and
the within-def order of aux records (`auxEqs_ord`), by restriction (`kindB_off`). -/
import Bridge.Close.FullLpCtx
import Bridge.Close.AvoidAux
import Bridge.Close.AvoidShape

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem mem_recNames_map' {l : List RK} {n : Name} : n ∈ recNames (l.map RK.toG) ↔ ∃ y ∈ l, n ∈ gNames y.toG := by
  simp only [recNames, List.flatMap_map, List.mem_flatMap]

/-- the constants `avoidC` looks at -/
def csK : Expr → List Name
  | .const n _ => [n]
  | .app f a | .lam f a _ | .forallE f a _ => csK f ++ csK a
  | _ => []

theorem avoidC_iffK {L : Name → Bool} : ∀ {e : Expr}, avoidC L e = true ↔ ∀ n ∈ csK e, L n = false
  | .const n _ => by simp [avoidC, csK]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp only [avoidC, Bool.and_eq_true, csK, List.mem_append, avoidC_iffK (e := f), avoidC_iffK (e := a)]
    exact ⟨fun h n hn => hn.elim (h.1 n) (h.2 n), fun h => ⟨fun n hn => h n (.inl hn), fun n hn => h n (.inr hn)⟩⟩
  | .bvar _ | .fvar _ _ | .sort _ | .letE .. | .lit _ | .proj .. => by simp [avoidC, csK]

theorem filterMap_suffix {α β : Type} (f : α → Option β) : ∀ (l : List α) (x : β) (ys : List β),
    x :: ys <:+ l.filterMap f → ∃ l1 a l2, l = l1 ++ a :: l2 ∧ f a = some x ∧ ys = l2.filterMap f
  | [], x, ys, h => by simp at h
  | a :: l, x, ys, h => by
    rw [List.filterMap_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨l1, a', l2, e, hf, hy⟩ := filterMap_suffix f l x ys h
      exact ⟨a :: l1, a', l2, by rw [e]; rfl, hf, hy⟩
    | some y =>
      rw [hfa] at h
      rcases List.suffix_cons_iff.mp h with h | h
      · simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], a, l, rfl, hfa, rfl⟩
      · obtain ⟨l1, a', l2, e, hf, hy⟩ := filterMap_suffix f l x ys h
        exact ⟨a :: l1, a', l2, by rw [e]; rfl, hf, hy⟩

/-- **`allSufK` from the full table**: `kindB` at `tabF` for every record and the avoidance at each suffix -/
theorem allSufK_full {tabF : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)}
    {kf : Nat} {R : List (List Ent)} : ∀ (xs : List RK),
    (∀ x ∈ xs, kindB tabF eqs K sig kf R x = true) →
    (∀ x ys, x :: ys <:+ xs → AvoidK sig kf (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x) →
    allSufK tabF eqs K sig kf R xs = true
  | [], _, _ => rfl
  | x :: xs, hk, hav => by
    simp only [allSufK, Bool.and_eq_true]
    refine ⟨?_, allSufK_full xs (fun y hy => hk y (List.mem_cons_of_mem _ hy))
      fun y ys h => hav y ys (h.trans (List.suffix_cons x xs))⟩
    unfold tabB
    rw [kindB_off x (hav x xs (List.suffix_refl _))]
    exact hk x List.mem_cons_self

/-- **the succ arm's aux records avoid the names of themselves and the records after them** (within `sAux`) -/
theorem sAux_avoidK (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) (i : Nat) (Γ : List Sh) (s : X)
    (hs : avoidX auxLike s = true)
    (hcl : ∀ n ∈ recNames (((auxEqs sig kf d i Γ s).reverse.filterMap thmRK).map RK.toG), closeName n = true) :
    ∀ x ys, x :: ys <:+ (auxEqs sig kf d i Γ s).reverse.filterMap thmRK →
      AvoidK sig kf (fun n => (recNames ((x :: ys).map RK.toG)).contains n) x := by
  intro x ys hsuf
  obtain ⟨R1, t, R2, eR, ht, hys⟩ := filterMap_suffix thmRK _ x ys hsuf
  have htm : t ∈ auxEqs sig kf d i Γ s := List.mem_reverse.mp (eR ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨k, hk, hr, -⟩ := thmRK_form ht
  have hNo : NoPre (fun n => (recNames ((x :: ys).map RK.toG)).contains n) := fun n hn => by
    refine hcl n ?_
    obtain ⟨y, hy, hny⟩ := mem_recNames_map'.mp (List.contains_iff_mem.mp hn)
    refine mem_recNames_map'.mpr ⟨y, ?_, hny⟩
    rw [eR, List.filterMap_append, List.filterMap_cons, ht]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_append_right _ List.mem_cons_self
    · rw [hys] at hy; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
  have hSh := thmRK_shapes hNo sig kf d i Γ s t htm x ht
  -- the right side avoids the names of `t` and of the aux equations after it in the record order
  have hPW := auxEqs_ord sig kf d i Γ s hs
  have eA : auxEqs sig kf d i Γ s = R2.reverse ++ t :: R1.reverse := by
    have := congrArg List.reverse eR; simpa using this
  have hhn : auxNameOf? t.n ≠ none := by rw [hk]; simp
  have hav : ∀ t' ∈ t :: R2, auxNameOf? t'.n ≠ none → avoidC (recL t') t.rhs = true := by
    intro t' ht' hn'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hPW.2 t' htm hn' hhn
    · have hp := hPW.1
      rw [eA] at hp
      exact (List.pairwise_append.mp hp).2.2 t' (List.mem_reverse.mpr ht') t List.mem_cons_self hn' hhn
  have hrhs : avoidC (fun n => (recNames ((x :: ys).map RK.toG)).contains n) t.rhs = true := by
    refine avoidC_iffK.mpr fun n hn => ?_
    cases hc : (recNames ((x :: ys).map RK.toG)).contains n
    · rfl
    · exfalso
      obtain ⟨y, hy, hny⟩ := mem_recNames_map'.mp (List.contains_iff_mem.mp hc)
      have key : ∀ t' ∈ t :: R2, ∀ r, thmRK t' = some r → n ∈ gNames r.toG → False := by
        intro t' ht' r hr' hn'
        obtain ⟨k', hk', -, hg'⟩ := thmRK_form hr'
        have := avoidC_iffK.mp (hav t' ht' (by rw [hk']; simp)) n hn
        rw [hg'] at hn'
        simp only [recL, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, hk', Option.some.injEq] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn'
        rcases hn' with rfl | rfl
        · exact this.2 rfl
        · exact this.1 rfl
      rcases List.mem_cons.mp hy with rfl | hy
      · exact key t List.mem_cons_self y ht hny
      · rw [hys] at hy
        obtain ⟨t', ht', hr'⟩ := List.mem_filterMap.mp hy
        exact key t' (List.mem_cons_of_mem _ ht') y hr' hny
  cases x with
  | aux t0 k0 h0 =>
    simp only [RK.rhs?, Option.some.injEq] at hr; rw [← hr] at hrhs
    exact ⟨fixOff_of hNo, hSh.1, hSh.2, hrhs⟩
  | cs envTs A B S rhs a0 b0 k0 n0 h0 =>
    simp only [RK.rhs?, Option.some.injEq] at hr; rw [← hr] at hrhs
    exact ⟨fixOff_of hNo, hSh.1, hSh.2.1, hSh.2.2.1, hSh.2.2.2, hrhs⟩
  | _ => simp [RK.rhs?] at hr

theorem kindB_R {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat}
    {R R' : List (List Ent)} {t : Thm} {x : RK} (ht : thmRK t = some x) :
    kindB tab eqs K sig kf R x = kindB tab eqs K sig kf R' x := by
  obtain ⟨-, -, hr, -⟩ := thmRK_form ht
  cases x <;> simp_all [kindB, RK.rhs?]

/-- **`LpPartsK`** at the full table, from `kindB` of the succ arm's aux records at the full table (`hkS`), their
heads (`hdBs`), the succ body mentioning no aux-shaped name (`hsA`) and the records' names being program names
(`hcl`) -/
theorem lpPartsK_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (_hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hkS : ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ lpSAux o kf e ps ls Mo fi z T0 s,
      kindB (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) x = true)
    (hdBs : ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG).all (fun g => g.all (hdB (lpT o kf))) = true)
    (hsA : avoidX auxLike s = true)
    (hcl : ∀ n ∈ recNames ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG), closeName n = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsK (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  obtain ⟨K0, hK⟩ := hkS
  refine ⟨K0, fun K hK0 => ⟨hdBs, allSufK_full _ (fun x hx => ?_) (sAux_avoidK _ kf _ _ _ s hsA hcl)⟩⟩
  obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hx
  rw [kindB_R ht]; exact hK K hK0 x hx

end Bridge.Close
