/- Bridge.Gen.RenProg: the program checks survive `renameProg`. -/
import Bridge.Real.VType
import Bridge.Close.Rename
import Bridge.GenNorm
import Bridge.GenR
import Bridge.GenCases

namespace Bridge.Gen.RenProg
open ConLeche Bridge Bridge.Real
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Close (renX renN renDom renameProg)

section ren
variable {D : List String} (hD : ∀ n ∈ D, reserved n = false)
include hD

theorem renN_res {n : String} (hn : reserved n = true) : renN D n = n := by
  have : D.contains n = false := by
    rcases hc : D.contains n with _ | _
    · rfl
    · have := hD n (List.contains_iff_mem.mp hc); rw [hn] at this; cases this
  exact Bridge.Close.renN_of_not this

theorem renX_c {n : String} {ls : List Nat} (hn : reserved n = true) : renX D (.c n ls) = .c n ls := by
  simp [renX, renN_res hD hn]

theorem renX_shTy : ∀ s : Sh, renX D (shTy s) = shTy s
  | .uw => renX_c hD (by decide)
  | .nt => renX_c hD (by decide)
  | .bf => renX_c hD (by decide)
  | .ls => by simp [shTy, renX, renN_res hD (n := "List") (by decide), renN_res hD (n := "UInt8") (by decide)]
  | .p a b => by
    simp [shTy, ExprSpec.apps, renX, renN_res hD (n := "Prod") (by decide), renX_shTy a, renX_shTy b]

end ren

theorem spine_renX (D : List String) : ∀ e : X,
    spine (renX D e) = (renX D (spine e).1, (spine e).2.map (renX D))
  | .app f a => by
    have := spine_renX D f
    simp only [renX, spine]
    rcases hs : spine f with ⟨h, as⟩
    rw [hs] at this
    simp only [Prod.mk.injEq] at this
    simp [this]
  | .c _ _ | .bv _ | .lam _ _ | .pi _ _ | .lt _ _ _ _ | .nat _ => rfl

theorem renX_apps' (D : List String) (n : String) (ls : List Nat) (as : List X) :
    renX D (apps (.c n ls) as) = apps (.c (renN D n) ls) (as.map (renX D)) := by
  rw [Bridge.Close.renX_apps]; rfl

theorem mapM_ren {D : List String} {rec rec' : List Sh → X → Option Sh}
    (h : ∀ Γ e s, rec Γ e = some s → rec' Γ (renX D e) = some s) (Γ : List Sh) :
    ∀ {as : List X} {ss : List Sh}, as.mapM (rec Γ) = some ss → (as.map (renX D)).mapM (rec' Γ) = some ss
  | [], ss, hx => hx
  | a :: as, ss, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.map_cons] at hx ⊢
    obtain ⟨s, hs, ss', hss, rfl⟩ := hx
    exact ⟨s, h _ _ _ hs, ss', mapM_ren h Γ hss, rfl⟩

/-- the generic arm of `xshApp` -/
theorem xshApp_gen {sig : String → Option (List Sh × Sh)} {rec : List Sh → X → Option Sh} {Γ : List Sh}
    {n : String} {ls : List Nat} {as : List X} (hn : n ∉ resNames) :
    xshApp sig rec Γ (apps (.c n ls) as) = if ls = [] then
        (match sig n with
        | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
        | none => match primSig n with
          | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
          | none => none) else none := by
  have hb : n ∉ VType.binNames := fun h => hn (by simp [resNames, h])
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c]
  split
  all_goals first
    | (exfalso; simp_all [resNames, VType.binNames]; done)
    | skip
  rename_i _ n' ls' as' _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  simp only [binInst_none hb]
  rfl


theorem apps_append_one (f : X) (as : List X) (a : X) : apps f (as ++ [a]) = .app (apps f as) a := by
  induction as generalizing f with
  | nil => rfl
  | cons b as ih => exact ih (.app f b)

theorem apps_spine : ∀ e : X, apps (spine e).1 (spine e).2 = e
  | .app f a => by
    have := apps_spine f
    simp only [spine]
    rcases hs : spine f with ⟨h, as⟩
    rw [hs] at this
    simp only at this ⊢
    rw [apps_append_one, this]
  | .c _ _ | .bv _ | .lam _ _ | .pi _ _ | .lt _ _ _ _ | .nat _ => rfl

theorem binInst_mem {n : String} {p : String × String} (h : binInst n = some p) : n ∈ VType.binNames := by
  unfold binInst at h; split at h <;> simp_all [VType.binNames]

theorem binInst_res {n : String} {i j : String} (h : binInst n = some (i, j)) :
    reserved i = true ∧ reserved j = true := by
  unfold binInst at h
  split at h <;> (cases h <;> exact ⟨by decide, by decide⟩)

theorem bin_res {n : String} (h : n ∈ VType.binNames) : reserved n = true := by
  simp only [VType.binNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prim_res {n : String} (h : VType.primSig n ≠ none) : reserved n = true := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  have := primSig_names hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- the six special heads -/
def spec6 : List String := ["OfNat.ofNat", "ite", "Prod.mk", "Prod.casesOn", "Nat.casesOn", "List.nil"]

/-- the generic arm of `xshApp` -/
theorem xshApp_gen' {sig : String → Option (List Sh × Sh)} {rec : List Sh → X → Option Sh} {Γ : List Sh}
    {n : String} {ls : List Nat} {as : List X} (hn : n ∉ spec6) :
    xshApp sig rec Γ (apps (.c n ls) as) = match binInst n with
      | some (i, j) =>
        match as with
        | [t1, t2, t3, inst, a, b] =>
          if ls = [0, 0, 0] ∧ t1 = U ∧ t2 = U ∧ t3 = U ∧ inst = apps (X.c i [0]) [U, X.c j []] ∧
              rec Γ a = some Sh.uw ∧ rec Γ b = some Sh.uw then some Sh.uw else none
        | _ => none
      | none =>
        if ls = [] then
          match sig n with
          | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
          | none => match VType.primSig n with
            | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
            | none => none
        else none := by
  simp only [xshApp, Bridge.Real.NanoTiny.spine_c]
  split
  all_goals first
    | (exfalso; simp_all [spec6]; done)
    | skip
  rename_i _ n' ls' as' _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  rfl

theorem renX_apps_fix {D : List String} (hD : ∀ n ∈ D, reserved n = false) {n : String} {ls : List Nat}
    {as : List X} (hn : reserved n = true) (has : ∀ a ∈ as, renX D a = a) :
    renX D (apps (.c n ls) as) = apps (.c n ls) as := by
  rw [renX_apps', renN_res hD hn, List.map_congr_left has, List.map_id']

theorem decHead_ren {D : List String} {d : X} {r : String} (hr : renN D r = r) (hne : r ≠ "")
    (h : decHead d = r) : decHead (renX D d) = r := by
  unfold decHead at h ⊢
  rw [spine_renX]
  generalize spine d = sp at h ⊢
  obtain ⟨hd, as⟩ := sp
  dsimp only at h ⊢
  split at h
  · rename_i n heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    subst h
    simp only [renX, List.map_cons, List.map_nil]
    rw [hr]
  · exact absurd h.symm hne

theorem renX_U {D : List String} (hD : ∀ n ∈ D, reserved n = false) : renX D U = U :=
  renX_c hD (by decide)

theorem renN_B {D : List String} (hB : "instDecidableEqBool" ∉ D) :
    renN D "instDecidableEqBool" = "instDecidableEqBool" :=
  Bridge.Close.renN_of_not (by simpa using hB)

theorem iteCond_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) (hB : "instDecidableEqBool" ∉ D)
    {r r' : X → Option Sh}
    (h : ∀ e s, r e = some s → r' (renX D e) = some s) {c d : X} (hc : iteCond r c d = true) :
    iteCond r' (renX D c) (renX D d) = true := by
  unfold iteCond at hc ⊢
  rw [spine_renX]
  generalize spine c = sp at hc ⊢
  obtain ⟨hd, as⟩ := sp
  dsimp only at hc ⊢
  split at hc
  · rename_i ls T I a b heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [renX, renN_res hD (n := "LT.lt") (by decide), List.map_cons, List.map_nil]
    simp only [decide_eq_true_eq] at hc ⊢
    rcases hc with ⟨h1, rfl, rfl, h4, h5, h6⟩ | ⟨h1, rfl, rfl, h4, h5, h6⟩
    · exact .inl ⟨h1, renX_U hD, renX_c hD (by decide), decHead_ren (renN_res hD (by decide)) (by decide) h4,
        h _ _ h5, h _ _ h6⟩
    · exact .inr ⟨h1, renX_c hD (by decide), renX_c hD (by decide),
        decHead_ren (renN_res hD (by decide)) (by decide) h4, h _ _ h5, h _ _ h6⟩
  · rename_i ls Bo q tt heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [renX, renN_res hD (n := "Eq") (by decide), List.map_cons, List.map_nil]
    rw [spine_renX]
    generalize spine q = sp' at hc ⊢
    obtain ⟨hd', as'⟩ := sp'
    dsimp only at hc ⊢
    split at hc
    · rename_i ls' T I a b heq'
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl⟩ := heq'
      simp only [renX, renN_res hD (n := "BEq.beq") (by decide), List.map_cons, List.map_nil]
      simp only [decide_eq_true_eq] at hc ⊢
      obtain ⟨h1, rfl, rfl, h4, h5, hc⟩ := hc
      refine ⟨h1, renX_c hD (by decide), renX_c hD (by decide), h4, decHead_ren (renN_B hB) (by decide) h5, ?_⟩
      rcases hc with ⟨rfl, rfl, g3, g4⟩ | ⟨rfl, rfl, g3, g4⟩
      · refine .inl ⟨renX_U hD, ?_, h _ _ g3, h _ _ g4⟩
        exact renX_apps_fix hD (by decide) (by simp [renX_U hD, renX_c hD (n := "instDecidableEqUInt64") (by decide)])
      · refine .inr ⟨renX_c hD (by decide), ?_, h _ _ g3, h _ _ g4⟩
        exact renX_apps_fix hD (by decide) (by simp [renX_c hD (n := "Nat") (by decide),
          renX_c hD (n := "instDecidableEqNat") (by decide)])
    · cases hc
  · cases hc

theorem bin_not_spec6 {n : String} (h : n ∈ VType.binNames) : n ∉ spec6 := by
  revert n; decide

theorem prim_not_spec6 {n : String} (h : VType.primSig n ≠ none) : n ∉ spec6 := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  have := primSig_names hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem spec6_res {n : String} (h : n ∈ spec6) : n ∈ resNames := by
  simp only [resNames, List.mem_append]; exact .inl (by simp only [spec6] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact h)

theorem xshApp_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) (hB : "instDecidableEqBool" ∉ D)
    {sig sig' : String → Option (List Sh × Sh)}
    (hsig : ∀ n p, sig n = some p → sig' (renN D n) = some p ∧ renN D n ∉ resNames)
    (hpr : ∀ n, VType.primSig n ≠ none → sig n = none → sig' n = none)
    {rec rec' : List Sh → X → Option Sh} (h : ∀ Γ e s, rec Γ e = some s → rec' Γ (renX D e) = some s)
    {Γ : List Sh} {e : X} {s : Sh} (hx : xshApp sig rec Γ e = some s) :
    xshApp sig' rec' Γ (renX D e) = some s := by
  have he := apps_spine e
  unfold xshApp at hx
  generalize hsp : spine e = sp at hx he
  obtain ⟨hd, as⟩ := sp
  dsimp only at hx he
  subst he
  split at hx
  · rename_i _ ls k i heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "OfNat.ofNat" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil, renX,
      renN_res hD (n := "UInt64") (by decide)]
    by_cases hc : ls = [0] ∧ i = (X.c "UInt64.instOfNat" []).app (X.nat k) ∧ k < 18446744073709551616
    · rw [if_pos hc] at hx
      obtain ⟨h1, rfl, h3⟩ := hc
      simp only [renX, renN_res hD (n := "UInt64.instOfNat") (by decide)]
      rw [if_pos ⟨h1, rfl, h3⟩]; exact hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls k i heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "OfNat.ofNat" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil, renX,
      renN_res hD (n := "Nat") (by decide)]
    by_cases hc : ls = [0] ∧ i = (X.c "instOfNatNat" []).app (X.nat k)
    · rw [if_pos hc] at hx
      obtain ⟨h1, rfl⟩ := hc
      simp only [renX, renN_res hD (n := "instOfNatNat") (by decide)]
      rw [if_pos ⟨h1, rfl⟩]; exact hx
    · rw [if_neg hc] at hx; cases hx
  · rename_i _ ls T c d t f heq
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [renX_apps', renN_res hD (by decide : reserved "ite" = true)]
    simp only [xshApp, Bridge.Real.NanoTiny.spine_c, List.map_cons, List.map_nil]
    rcases hta : rec Γ t with _ | a <;> rcases hfb : rec Γ f with _ | b <;> rw [hta, hfb] at hx <;>
      simp only at hx <;> try (cases hx; done)
    rw [h _ _ _ hta, h _ _ _ hfb]
    simp only
    by_cases hc : a = b ∧ ls = [1] ∧ T = shTy a ∧ flatSh a = true ∧ iteCond (rec Γ) c d = true
    · rw [if_pos hc] at hx
      obtain ⟨h1, h2, rfl, h4, h5⟩ := hc
      rw [if_pos ⟨h1, h2, renX_shTy hD a, h4, iteCond_ren hD hB (h Γ) h5⟩]; exact hx
    · rw [if_neg hc] at hx; cases hx
  · sorry
  · sorry
  · rename_i _ n ls as' _ _ _ _ _ _ _ heq
    simp only [Prod.mk.injEq, X.c.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    rw [renX_apps']
    sorry
  · cases hx

end Bridge.Gen.RenProg
