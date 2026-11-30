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
open Bridge.Real.NanoTiny (U)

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
  split at h <;> first
    | (cases h)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by decide, by decide⟩)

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

theorem decHead_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) {d : X} {r : String}
    (hr : reserved r = true) (h : decHead d = r) : decHead (renX D d) = r := by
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
    rw [renN_res hD hr]
  · subst h; exact absurd hr (by decide)

theorem renX_U {D : List String} (hD : ∀ n ∈ D, reserved n = false) : renX D U = U :=
  renX_c hD (by decide)

theorem iteCond_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false) {r r' : X → Option Sh}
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
    · refine .inl ⟨h1, renX_U hD, renX_c hD (by decide), decHead_ren hD (by decide) h4, h _ _ h5, h _ _ h6⟩
    · refine .inr ⟨h1, renX_c hD (by decide), renX_c hD (by decide), decHead_ren hD (by decide) h4, h _ _ h5, h _ _ h6⟩
  · split at hc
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
        refine ⟨h1, renX_c hD (by decide), renX_c hD (by decide), h4, decHead_ren hD (by decide) h5, ?_⟩
        rcases hc with ⟨rfl, rfl, g3, g4⟩ | ⟨rfl, rfl, g3, g4⟩
        · refine .inl ⟨renX_U hD, ?_, h _ _ g3, h _ _ g4⟩
          simp only [renX, ExprSpec.apps, renN_res hD (n := "instBEqOfDecidableEq") (by decide),
            renN_res hD (n := "instDecidableEqUInt64") (by decide), renX_U hD]
        · refine .inr ⟨renX_c hD (by decide), ?_, h _ _ g3, h _ _ g4⟩
          simp only [renX, ExprSpec.apps, renN_res hD (n := "instBEqOfDecidableEq") (by decide),
            renN_res hD (n := "instDecidableEqNat") (by decide), renX_c hD (n := "Nat") (by decide)]
      · cases hc
    · cases hc

end Bridge.Gen.RenProg
