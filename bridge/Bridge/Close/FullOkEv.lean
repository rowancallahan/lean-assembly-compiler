/- Bridge.Close.FullOkEv (EXPR-1): the shared FullOk target and its assembly from per-kind parts.

TARGET (each owner proves their slice in this `Ev2` form, at `o' := renameProg o`, for `emitXs src = .ok o`):
* `.aux`  (CLOSE-PORT): `Ev2 fun K kf => KindOk K kf o' RK.isAux`
* `.cs`   (CLOSE-PORT): `Ev2 fun K kf => KindOk K kf o' RK.isCs`
* `.pd`   (ALT-A):      `Ev2 fun K kf => KindOk K kf o' RK.isPd`
* `.it`   (done, `itB_full`; ALT-A's `kindB_it` is the same): `Ev2 fun K kf => KindOk K kf o' RK.isIt`
* `.lp`   (ALT-C):      `Ev2 fun K kf => LpOk K kf o'`
`fullOkEv_of_kinds` combines them into `Ev2 fun K kf => FullOk K kf o'` (fuels: max of the bounds). -/
import Bridge.Close.ProgCkSplit
import Bridge.Close.FullIt

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.GenNorm

/-- holds from some `kf0` on, and for each such `kf` from some `K0` on -/
def Ev2 (P : Nat → Nat → Prop) : Prop := ∃ kf0, ∀ kf, kf0 ≤ kf → ∃ K0, ∀ K, K0 ≤ K → P K kf

theorem Ev2.and {P Q : Nat → Nat → Prop} (hP : Ev2 P) (hQ : Ev2 Q) : Ev2 fun K kf => P K kf ∧ Q K kf := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  refine ⟨max a b, fun kf hkf => ?_⟩
  obtain ⟨A, hA⟩ := ha kf (by omega)
  obtain ⟨B, hB⟩ := hb kf (by omega)
  exact ⟨max A B, fun K hK => ⟨hA K (by omega), hB K (by omega)⟩⟩

theorem Ev2.mono {P Q : Nat → Nat → Prop} (hP : Ev2 P) (h : ∀ K kf, P K kf → Q K kf) : Ev2 Q := by
  obtain ⟨a, ha⟩ := hP
  exact ⟨a, fun kf hkf => let ⟨A, hA⟩ := ha kf hkf; ⟨A, fun K hK => h K kf (hA K hK)⟩⟩

def RK.isAux : RK → Bool | .aux .. => true | _ => false
def RK.isCs : RK → Bool | .cs .. => true | _ => false
def RK.isPd : RK → Bool | .pd .. => true | _ => false
def RK.isIt : RK → Bool | .it .. => true | _ => false

/-- `kindB` at the full table for the records `sel` picks -/
def KindOk (K kf : Nat) (o : List (String × X × X)) (sel : RK → Bool) : Prop :=
  ∀ x ∈ genClose kf o, sel x = true →
    kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) x = true

/-- FullOk's loop conjunct -/
def LpOk (K kf : Nat) (o : List (String × X × X)) : Prop :=
  ∀ x S, (x :: S) <:+ genClose kf o → LpFull (closeTab (Gen.progHeadsF kf o)) K (sigOf o) kf (groupsOf kf o) x S

theorem fullOk_of_kinds {K kf : Nat} {o : List (String × X × X)} (ha : KindOk K kf o RK.isAux)
    (hc : KindOk K kf o RK.isCs) (hp : KindOk K kf o RK.isPd) (hi : KindOk K kf o RK.isIt) (hl : LpOk K kf o) :
    FullOk K kf o := by
  refine ⟨fun x hx hlp => ?_, hl⟩
  cases x with
  | aux => exact ha _ hx rfl
  | cs => exact hc _ hx rfl
  | pd => exact hp _ hx rfl
  | it => exact hi _ hx rfl
  | lp => cases hlp

/-- **the assembly**: FullOk at all large fuels from the five slices -/
theorem fullOkEv_of_kinds {o : List (String × X × X)} (ha : Ev2 fun K kf => KindOk K kf o RK.isAux)
    (hc : Ev2 fun K kf => KindOk K kf o RK.isCs) (hp : Ev2 fun K kf => KindOk K kf o RK.isPd)
    (hi : Ev2 fun K kf => KindOk K kf o RK.isIt) (hl : Ev2 fun K kf => LpOk K kf o) :
    Ev2 fun K kf => FullOk K kf o :=
  ((((ha.and hc).and hp).and hi).and hl).mono fun _ _ h => fullOk_of_kinds h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.GenNorm

/-- a fuel above every `.it` record's need -/
def itBound : List RK → Nat
  | [] => 19
  | .it s :: xs => max (3 * pc s + 4) (itBound xs)
  | _ :: xs => itBound xs

theorem itBound_ge : ∀ (xs : List RK), 19 ≤ itBound xs ∧ ∀ s, RK.it s ∈ xs → 3 * pc s + 4 ≤ itBound xs
  | [] => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs => by
    obtain ⟨h1, h2⟩ := itBound_ge xs
    cases x with
    | it s0 =>
      refine ⟨by simp only [itBound]; omega, fun s hs => ?_⟩
      simp only [itBound]
      rcases List.mem_cons.1 hs with e | e
      · cases e; omega
      · have := h2 s e; omega
    | _ =>
      refine ⟨h1, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with e | e
      · cases e
      · exact h2 s e

/-- **the `.it` slice**, for every program -/
theorem itSlice (o : List (String × X × X)) : Ev2 fun K kf => KindOk K kf o RK.isIt := by
  refine ⟨0, fun kf _ => ⟨itBound (genClose kf o), fun K hK x hx hsel => ?_⟩⟩
  cases x with
  | it s =>
    obtain ⟨h1, h2⟩ := itBound_ge (genClose kf o)
    exact itB_full _ s K (by omega) (by have := h2 s hx; omega)
  | _ => cases hsel

end Bridge.Close
