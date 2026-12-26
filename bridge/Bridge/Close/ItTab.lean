/- Bridge.Close.ItTab: the TABLE conjuncts of `itB` at the table `ProgCk` evaluates `.it s` records at, namely
`tabB (closeTab ph) L` with `recNames L` all `closeName`: they hold for every program heads `ph`, every such `L`,
every shape `s` and every fuel `K ≥ 3 * pc s + 4` (`K ≥ 19` for `deqB`); `tyOk`/`infer` are monotone in the fuel. -/
import Bridge.Close.Gen
import Bridge.Close.ItClosed
import Bridge.Gen.Local

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Gen.InferN (consts)

/-- `tyOk` is monotone in the fuel -/
theorem tyOk_mono {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} {k k' : Nat} {e S : Expr}
    (h : Engine.tyOk tab eqs Γ k e S = true) (hk : k ≤ k') : Engine.tyOk tab eqs Γ k' e S = true := by
  cases hi : infer tab eqs Γ k e with
  | none => simp [Engine.tyOk, hi] at h
  | some T =>
    have := Bridge.Gen.InferN.infer_mono hi hk
    simp only [Engine.tyOk, hi, this] at h ⊢; exact h

/-- a name the table `closeTab ph` answers from its fixed prefix, and no record name -/
def goodN (n : Name) : Bool := !closeName n && ((Gen.fragPre ++ deqHeads).lookup n).isSome

theorem tab_good (ph : List (Name × Head)) (L : List (List Ent)) (hL : (recNames L).all closeName = true)
    {n : Name} (hn : goodN n = true) : tabB (closeTab ph) L n = closeTab [] n := by
  simp only [goodN, Bool.and_eq_true, Bool.not_eq_true'] at hn
  have hc : (recNames L).contains n = false := by
    cases hc : (recNames L).contains n
    · rfl
    · have hm : n ∈ recNames L := by simpa using hc
      have := (List.all_eq_true.mp hL) n hm
      rw [hn.1] at this; cases this
  rw [tabB, tabOff_ag _ _ n hc]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn.2
  show List.lookup n ((Gen.fragPre ++ deqHeads) ++ ph) = List.lookup n ((Gen.fragPre ++ deqHeads) ++ [])
  have h1 := List.lookup_append (l₁ := Gen.fragPre ++ deqHeads) (l₂ := ph) (k := n)
  have h2 := List.lookup_append (l₁ := Gen.fragPre ++ deqHeads) (l₂ := []) (k := n)
  rw [h1, h2, hv]; rfl

theorem tyOk_tab (ph : List (Name × Head)) (L : List (List Ent)) (hL : (recNames L).all closeName = true)
    {Γ : List Expr} {k : Nat} {e S : Expr}
    (h : Engine.tyOk (closeTab []) Gen.fragEqs Γ k e S = true) (hg : ∀ n ∈ consts e, goodN n = true) :
    Engine.tyOk (tabB (closeTab ph) L) Gen.fragEqs Γ k e S = true :=
  Bridge.Gen.InferN.tyOk_tab_local (tab := closeTab []) h fun n hn => tab_good ph L hL (hg n hn)

/-- (a) -/
theorem deqB_tab (ph : List (Name × Head)) (L : List (List Ent)) (hL : (recNames L).all closeName = true)
    (K : Nat) (hK : 19 ≤ K) : deqB (tabB (closeTab ph) L) Gen.fragEqs K = true := by
  have h0 : deqB (closeTab []) Gen.fragEqs 19 = true := by decide +kernel
  have hg : (deqThms.all fun t => (consts t.S ++ consts t.lhs ++ consts t.rhs).all goodN) = true := by
    decide +kernel
  simp only [deqB, List.all_eq_true, Bool.and_eq_true] at h0 hg ⊢
  intro t ht
  have h1 := h0 t ht
  have h2 := hg t ht
  simp only [List.mem_append] at h2
  refine ⟨⟨tyOk_tab ph L hL (tyOk_mono h1.1.1 hK) fun n hn => h2 n (.inl (.inl hn)),
    tyOk_tab ph L hL (tyOk_mono h1.1.2 hK) fun n hn => h2 n (.inl (.inr hn))⟩,
    tyOk_tab ph L hL (tyOk_mono h1.2 hK) fun n hn => h2 n (.inr hn)⟩

/-- (b) -/
theorem ofNat_tab (ph : List (Name × Head)) (L : List (List Ent)) (hL : (recNames L).all closeName = true) :
    (tabB (closeTab ph) L (nm2 "UInt64" "ofNat") == some ⟨[], [Real.Tiny.natC], Real.NanoDen.u64C⟩) = true := by
  have hg : goodN (nm2 "UInt64" "ofNat") = true := by decide +kernel
  rw [tab_good ph L hL hg]; decide +kernel

/-! (c) -/

/-- the number of pair nodes -/
def pc : Sh → Nat
  | .p a b => pc a + pc b + 1
  | _ => 0

theorem consts_trS : ∀ s : Sh, ∀ n ∈ consts (trS s),
    n ∈ [nm "Prod", nm "UInt64", nm "Nat", nm "List", nm "UInt8", nm "Buf"]
  | .uw, n, h => by
    have e : consts (trS .uw) = [nm "UInt64"] := rfl
    rw [e] at h; simp only [List.mem_singleton] at h; subst h; decide
  | .un .w32, n, h => by
    have e : consts (trS (.un .w32)) = [nm "UInt8"] := rfl
    rw [e] at h; simp only [List.mem_singleton] at h; subst h; decide
  | .nt, n, h => by
    have e : consts (trS .nt) = [nm "Nat"] := rfl
    rw [e] at h; simp only [List.mem_singleton] at h; subst h; decide
  | .ls, n, h => by
    have e : consts (trS .ls) = [nm "List", nm "UInt8"] := rfl
    rw [e] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
  | .bf, n, h => by
    have e : consts (trS .bf) = [nm "Buf"] := rfl
    rw [e] at h; simp only [List.mem_singleton] at h; subst h; decide
  | .p a b, n, h => by
    have e : trS (.p a b) = .app (.app (.const (nm "Prod") [.zero, .zero]) (trS a)) (trS b) := rfl
    rw [e] at h
    simp only [consts, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · simp [h]
    · exact consts_trS a n h
    · exact consts_trS b n h

theorem goodN_trS (s : Sh) : ∀ n ∈ consts (trS s), goodN n = true := by
  intro n hn
  have h6 : ([nm "Prod", nm "UInt64", nm "Nat", nm "List", nm "UInt8", nm "Buf"].all goodN) = true := by
    decide +kernel
  exact List.all_eq_true.mp h6 n (consts_trS s n hn)

theorem shT_ok (s : Sh) :
    ((Gen.InferN.sortOf s == Expr.sort (.succ .zero)) || Gen.fragEqs.contains (Gen.InferN.sortOf s, Expr.sort (.succ .zero))) = true := by
  cases s <;> first | decide +kernel | (simp only [Gen.InferN.sortOf]; decide +kernel)

set_option linter.deprecated false in
theorem infer_prod {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} {A B TA TB : Expr} {i : Nat}
    (ht : tab (nm "Prod") = some GenIte.prodHead) (ha : infer tab eqs Γ (i + 2) A = some TA)
    (hb : infer tab eqs Γ (i + 1) B = some TB)
    (hA : ((TA == Expr.sort (.succ .zero)) || eqs.contains (TA, Expr.sort (.succ .zero))) = true)
    (hB : ((TB == Expr.sort (.succ .zero)) || eqs.contains (TB, Expr.sort (.succ .zero))) = true) :
    infer tab eqs Γ (i + 4) (.app (.app (.const (nm "Prod") [.zero, .zero]) A) B) =
      some (.sort (.max (.succ .zero) (.succ .zero))) := by
  show infer tab eqs Γ (i + 3 + 1) _ = _
  unfold infer
  simp only [Engine.spine, ht]
  have hc : chkArgs tab eqs Γ (i + 3) GenIte.prodHead.ps [.zero, .zero] GenIte.prodHead.Ts [A, B] [] = true := by
    simp only [GenIte.prodHead, chkArgs, ha, hb]
    have e1 : substB [] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.sort (Level.param (nm "u")).succ)) =
        .sort (.succ .zero) := by decide +kernel
    have e2 : ∀ X, substB [X] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.sort (Level.param (nm "v")).succ)) =
        .sort (.succ .zero) := fun X => rfl
    rw [e1, e2, hA, hB]; rfl
  have hcond : [Level.zero, Level.zero].length = GenIte.prodHead.ps.length ∧
      chkArgs tab eqs Γ (i + 3) GenIte.prodHead.ps [Level.zero, Level.zero] GenIte.prodHead.Ts [A, B] [] = true :=
    ⟨rfl, hc⟩
  exact (ite_eq_left hcond).trans rfl

theorem infer_trS : ∀ (s : Sh) (K : Nat), 3 * pc s + 4 ≤ K →
    infer (closeTab []) Gen.fragEqs [] K (trS s) = some (Gen.InferN.sortOf s)
  | .uw, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (trS .uw) = some (Gen.InferN.sortOf .uw) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [pc] at hK; omega)
  | .un .w32, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (trS (.un .w32)) = some (Gen.InferN.sortOf (.un .w32)) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [pc] at hK; omega)
  | .nt, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (trS .nt) = some (Gen.InferN.sortOf .nt) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [pc] at hK; omega)
  | .ls, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (trS .ls) = some (Gen.InferN.sortOf .ls) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [pc] at hK; omega)
  | .bf, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (trS .bf) = some (Gen.InferN.sortOf .bf) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [pc] at hK; omega)
  | .p a b, K, hK => by
    simp only [pc] at hK
    obtain ⟨i, rfl⟩ : ∃ i, K = i + 4 := ⟨K - 4, by omega⟩
    have ha := infer_trS a (i + 2) (by omega)
    have hb := infer_trS b (i + 1) (by omega)
    have hA := shT_ok a
    have hB := shT_ok b
    have e : trS (.p a b) = .app (.app (.const (nm "Prod") [.zero, .zero]) (trS a)) (trS b) := rfl
    have ht : closeTab [] (nm "Prod") = some GenIte.prodHead := by decide +kernel
    rw [e]
    exact infer_prod ht ha hb hA hB

/-- (c) -/
theorem trS_tab (ph : List (Name × Head)) (L : List (List Ent)) (hL : (recNames L).all closeName = true)
    (s : Sh) (K : Nat) (hK : 3 * pc s + 4 ≤ K) :
    Engine.tyOk (tabB (closeTab ph) L) Gen.fragEqs [] K (trS s) (.sort L1) = true := by
  refine tyOk_tab ph L hL ?_ (goodN_trS s)
  have h := shT_ok s
  simp only [Engine.tyOk, infer_trS s K hK]
  cases s <;> first | exact h | (simp only [Gen.InferN.sortOf] at h ⊢; exact h)

/-- **`itB` at the program's tables**, for every shape, from fuel `max 19 (3 * pc s + 4)` on -/
theorem itB_tab (ph : List (Name × Head)) (L : List (List Ent)) (hL : (recNames L).all closeName = true)
    (s : Sh) (K : Nat) (hK : 19 ≤ K) (hK' : 3 * pc s + 4 ≤ K) :
    itB (tabB (closeTab ph) L) Gen.fragEqs K s = true := by
  have h1 := deqB_tab ph L hL K hK
  have h2 := ofNat_tab ph L hL
  have h3 := trS_tab ph L hL s K hK'
  have h4 := itRecs_ok s
  have h5 := itRecs_nodup s
  simp only [beq_iff_eq] at h2
  simp only [itB, h1, h2, h3, h4, h5, beq_self_eq_true, Bool.and_true]

end Bridge.Close

