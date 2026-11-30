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


theorem xshApp_ren {D : List String} (hD : ∀ n ∈ D, reserved n = false)
    {sig sig' : String → Option (List Sh × Sh)}
    (hsig : ∀ n p, sig n = some p → sig' (renN D n) = some p ∧ renN D n ∉ resNames)
    (hpr : ∀ n, VType.primSig n ≠ none → sig n = none → sig' n = none)
    {rec rec' : List Sh → X → Option Sh} (h : ∀ Γ e s, rec Γ e = some s → rec' Γ (renX D e) = some s)
    {Γ : List Sh} {e : X} {s : Sh} (hx : xshApp sig rec Γ e = some s) :
    xshApp sig' rec' Γ (renX D e) = some s := by
  unfold xshApp at hx ⊢
  rw [spine_renX]
  generalize spine e = sp at hx ⊢
  obtain ⟨hd, as⟩ := sp
  dsimp only at hx ⊢
  split at hx
  all_goals (rename_i heq; trace_state; sorry)

end Bridge.Gen.RenProg
