/- Bridge.Close.FullCs (FullOk, the `.cs` half): every `.cs` record of `genClose kf o` passes `csB` at the full
program table; with `FullAuxGen.aux_full`, every `.aux` / `.cs` record passes `kindB` there (`auxcs_full`). -/
import Bridge.Close.FullPAuxGen
import Bridge.Close.FullPInh
import Bridge.Close.FullPCsSyn

namespace Bridge.Close.P
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- a shape's type has sort `Sort 1` at the full table (empty context) -/
theorem trS_full (ph : List (Name × Head)) (s : Sh) (K : Nat) (hK : 3 * pc s + 4 ≤ K) :
    Engine.tyOk (closeTab ph) Gen.fragEqs [] K (trS s) (.sort L1) = true := by
  refine Bridge.Gen.InferN.tyOk_tab_local (tab := closeTab []) ?_ (fun n hn => closeTab_good ph (goodN_trS s n hn))
  have h := shT_ok s
  simp only [Engine.tyOk, infer_trS s K hK]
  cases s <;> first | exact h | (simp only [shT] at h ⊢; exact h)

theorem inhS_full (ph : List (Name × Head)) (s : Sh) (K : Nat) (hK : nI s ≤ K) :
    Engine.tyOk (closeTab ph) Gen.fragEqs [] K (inhS s) (trS s) = true :=
  Bridge.Gen.InferN.tyOk_tab_local (tab := closeTab []) (inhS_tab0 s K hK)
    (fun n hn => closeTab_good ph (goodN_inhS s n hn))

theorem casesThm_Ts (name : Name) (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    (casesThm name Γ l r S rhs).Ts = (Γ.map trS).reverse ++ [trS l, trS r] := by
  simp [casesThm]

/-- **`csB` of a `Prod.casesOn` aux equation at the full program table**, from its `Thm.ok` there -/
theorem csB_tab (ph : List (Name × Head)) {K : Nat} {name : Name} {Γ : List Sh} {l r S : Sh} {rhs : Expr}
    (hn : isAuxName name = true)
    (hok : (casesThm name Γ l r S rhs).ok (closeTab ph) Gen.fragEqs K = true) (hgp : GP rhs)
    (hK : ∀ s ∈ S :: r :: l :: Γ, nI s + 4 ≤ K) :
    csB (closeTab ph) Gen.fragEqs K (Γ.map trS).reverse (trS l) (trS r) (trS S) rhs (inhS l) (inhS r) name
      (name.str "eq") = true := by
  simp only [Thm.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  have hTs := casesThm_Ts name Γ l r S rhs
  rw [hTs] at h1 h4 h5 h7
  have hk3 : ∀ s ∈ S :: r :: l :: Γ, 3 * pc s + 4 ≤ K := fun s hs => by
    have := hK s hs; have := (pc_le_nI s).2; omega
  have hkI : ∀ s ∈ S :: r :: l :: Γ, nI s ≤ K := fun s hs => by have := hK s hs; omega
  have hmem : ∀ x ∈ (Γ.map trS).reverse ++ [trS l, trS r], ∃ s ∈ S :: r :: l :: Γ, x = trS s := by
    intro x hx
    simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨s, hs, rfl⟩ | rfl | rfl
    · exact ⟨s, by simp [hs], rfl⟩
    · exact ⟨l, by simp, rfl⟩
    · exact ⟨r, by simp, rfl⟩
  have hne := aux_ne hn
  have hlen : ((Γ.map trS).reverse ++ [trS l, trS r]).length = (Γ.map trS).reverse.length + 2 := by simp
  have hwr : EngineLam.wfk ((Γ.map trS).reverse.length + 2) rhs = true := by
    rw [← hlen]; exact Bridge.Real.TySubst.sc_wfk h4
  have hsyn := cs_syn (envTs := (Γ.map trS).reverse) (A := trS l) (B := trS r) (S := trS S) (rhs := rhs) name
    (fun T hT => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hT)
      exact ⟨GP_trS s, fun j => wfk_trS j s⟩)
    ⟨GP_trS l, fun j => wfk_trS j l⟩ ⟨GP_trS r, fun j => wfk_trS j r⟩ ⟨GP_trS S, fun j => wfk_trS j S⟩ hgp hwr
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsyn
  simp only [csB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact closeTab_pre ph (by decide +kernel)
  · exact closeTab_pre ph (by decide +kernel)
  · exact str_ne name "eq"
  · exact hne.1
  · exact hne.2.1
  · exact hne.2.2.1
  · exact hne.2.2.2
  · exact List.all_eq_true.mp h1
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := hmem x hx
    exact sortTyB_trS ph s K (hk3 s hs)
  · exact trS_full ph l K (hk3 l (by simp))
  · exact trS_full ph r K (hk3 r (by simp))
  · exact inhS_full ph l K (hkI l (by simp))
  · exact inhS_full ph r K (hkI r (by simp))
  · exact trS_full ph S K (hk3 S (by simp))
  · exact h5
  · exact h7
  · exact h2
  · exact hgp.2.1
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · intro q hq
    exact ⟨fragEqs_noC_aux name (by simp [auxish, hn]) q hq,
      fragEqs_noC_aux (name.str "eq") (by simp [auxish, auxNameOf?, hn]) q hq⟩

/-- a fuel for the telescopes, result shapes and inhabitants of `L` -/
def needI (T : Expr) : Nat := match shOfE T with | some s => nI s + 4 | none => 0
def fuelCs (L : List Thm) : Nat := (L.flatMap (fun t => t.S :: t.Ts)).foldl (fun m T => max m (needI T)) 0

theorem fuelCs_le {L : List Thm} {t : Thm} (ht : t ∈ L) {s : Sh} (hs : trS s ∈ t.S :: t.Ts) : nI s + 4 ≤ fuelCs L := by
  have h := (le_foldl_max needI (L.flatMap (fun t => t.S :: t.Ts)) 0).2 (trS s) (List.mem_flatMap.mpr ⟨t, ht, hs⟩)
  have e : needI (trS s) = nI s + 4 := by simp [needI, shOfE_trS]
  rw [e] at h; exact h

theorem foldl_max_le {α : Type} (f : α → Nat) (B : Nat) : ∀ (l : List α) (m : Nat), m ≤ B → (∀ x ∈ l, f x ≤ B) →
    l.foldl (fun m x => max m (f x)) m ≤ B
  | [], _, hm, _ => hm
  | a :: l, m, hm, h =>
    foldl_max_le f B l (max m (f a)) (Nat.max_le.mpr ⟨hm, h a List.mem_cons_self⟩)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem needT_le (T : Expr) : needT T ≤ needI T := by
  unfold needT needI
  cases shOfE T with
  | none => exact Nat.le_refl _
  | some s => have := (pc_le_nI s).2; show 3 * pc s + 4 ≤ nI s + 4; omega

theorem fuelOf_le_cs (L : List Thm) : fuelOf L ≤ fuelCs L := by
  refine foldl_max_le needT _ _ 0 (Nat.zero_le _) (fun T hT => ?_)
  obtain ⟨t, ht, hTt⟩ := List.mem_flatMap.mp hT
  have h : needI T ≤ fuelCs L :=
    (le_foldl_max needI (L.flatMap (fun t : Thm => t.S :: t.Ts)) 0).2 T
      (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_of_mem _ hTt⟩)
  exact Nat.le_trans (needT_le T) h

/-- **every `.cs` record of `genClose kf o` passes `csB` at the full program table** -/
theorem cs_full {kf K : Nat} {o : List (String × X × X)} (hK : fuelCs (allEqs kf o) ≤ K)
    (hok : (Gen.fragThms kf o).all (fun t => t.ok (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K) = true)
    {envTs : List Expr} {A B S rhs a0 b0 : Expr} {k n : Name} {hint : ReducibilityHint}
    (hx : RK.cs envTs A B S rhs a0 b0 k n hint ∈ genClose kf o) :
    csB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K envTs A B S rhs a0 b0 k n = true := by
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp (genClose_sub hx)
  obtain ⟨d, i, Γ, b, u, hu, hue, hrk⟩ := thm_of_defRecs hxe nofun nofun nofun
  have hall : u ∈ allEqs kf o := List.mem_flatMap.mpr ⟨e, he, hue⟩
  have hok' := List.all_eq_true.mp hok u (List.mem_append_right _ hall)
  have hgood := auxEqs_good _ _ _ _ _ _ u hu
  rcases aux_form _ _ _ _ _ _ u hu with ⟨s, hs⟩ | ⟨name, Ts, S', rhs', hk0, -, rfl⟩ |
    ⟨name, Γ', l, r, S', rhs', hk0, -, rfl⟩
  · exfalso
    have hn : Gen.auxName? u.n = none := by
      simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact auxName_ite s
    unfold thmRK at hrk; rw [hn] at hrk; cases hrk
  · exfalso
    have hp := pmk_aux name Ts.length
    unfold thmRK at hrk
    rw [show Gen.auxName? (auxThm name Ts S' rhs').n = some name from hk0] at hrk
    simp only at hrk
    rw [show (auxThm name Ts S' rhs').lhs = Engine.apps (.const name []) (bvarsE Ts.length) from rfl, hp] at hrk
    simp only [Option.some.injEq] at hrk
    cases hrk
  · have hp : (Gen.lastArg (casesThm name Γ' l r S' rhs').lhs).bind Gen.pmkArgs? = some (trS l, trS r) := by
      show (Gen.lastArg (Engine.apps (.const name []) (bvarsE2 Γ'.length ++ [pmkC l r (.bvar 1) (.bvar 0)]))).bind
        Gen.pmkArgs? = _
      rw [apps_snoc]; rfl
    unfold thmRK at hrk
    rw [show Gen.auxName? (casesThm name Γ' l r S' rhs').n = some name from hk0] at hrk
    simp only at hrk
    rw [hp] at hrk
    simp only [Option.some.injEq, RK.cs.injEq] at hrk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hrk
    have hT := casesThm_Ts name Γ' l r S' rhs'
    have e1 : (casesThm name Γ' l r S' rhs').Ts.take ((casesThm name Γ' l r S' rhs').Ts.length - 2) =
        (Γ'.map trS).reverse := by rw [hT]; simp
    have e2 : inhE (trS l) = inhS l := by simp [inhE, shOfE_trS]
    have e3 : inhE (trS r) = inhS r := by simp [inhE, shOfE_trS]
    rw [e1, e2, e3]
    refine csB_tab _ (isAux_of_eq hk0) hok' ⟨hgood.1, hgood.2.1, hgood.2.2.1⟩ (fun s hs => ?_)
    refine Nat.le_trans (fuelCs_le hall (s := s) ?_) hK
    rw [hT]
    simp only [List.mem_cons] at hs
    rcases hs with rfl | rfl | rfl | hs
    · exact List.mem_cons_self
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem hs)))

/-- **FullOk's `.aux` / `.cs` half**: every `.aux` or `.cs` record of `genClose kf o` passes `kindB` at the full
program table, at every fuel `K ≥ fuelCs (allEqs kf o)` at which the program's equations pass `Thm.ok` there -/
theorem auxcs_full {kf K : Nat} {o : List (String × X × X)} (hK : fuelCs (allEqs kf o) ≤ K)
    (hok : (Gen.fragThms kf o).all (fun t => t.ok (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K) = true)
    {x : RK} (hx : x ∈ genClose kf o)
    (hkind : (∃ t k hint, x = .aux t k hint) ∨ ∃ envTs A B S rhs a0 b0 k n hint, x = .cs envTs A B S rhs a0 b0 k n hint) :
    kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) x = true := by
  rcases hkind with ⟨t, k, hint, rfl⟩ | ⟨envTs, A, B, S, rhs, a0, b0, k, n, hint, rfl⟩
  · exact aux_full (Nat.le_trans (fuelOf_le_cs _) hK) hok hx
  · exact cs_full hK hok hx

end Bridge.Close.P
