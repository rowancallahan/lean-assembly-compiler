import Bridge.Close.NGood
import Bridge.Close.StepB

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem ecl_lamV : ∀ (Ts : List Expr) {r : Expr}, (∀ T ∈ Ts, ecl T = true) → ecl r = true →
    ecl (Gen.lamV Ts r) = true
  | [], _, _, hr => hr
  | T :: Ts, r, hT, hr => by
    have ih := ecl_lamV Ts (fun T h => hT T (List.mem_cons_of_mem _ h)) hr
    show (ecl T && ecl (Gen.lamV Ts r) && (BinderMeta.mk .never).pw == .never) = true
    simp [hT T List.mem_cons_self, ih]

theorem ecl_piV : ∀ (Ts : List Expr) {S : Expr}, (∀ T ∈ Ts, ecl T = true) → ecl S = true →
    ecl (piV Ts S) = true
  | [], _, _, hS => hS
  | T :: Ts, S, hT, hS => by
    have ih := ecl_piV Ts (fun T h => hT T (List.mem_cons_of_mem _ h)) hS
    show (ecl T && ecl (piV Ts S) && (BinderMeta.mk .never).pw == .never) = true
    simp [hT T List.mem_cons_self, ih]

theorem wfk_lamV_aux : ∀ (Ts : List Expr) {r : Expr} (k : Nat), (∀ T ∈ Ts, EngineLam.wfk 0 T = true) →
    EngineLam.wfk (k + Ts.length) r = true → EngineLam.wfk k (Gen.lamV Ts r) = true
  | [], _, k, _, hr => by simpa [Gen.lamV] using hr
  | T :: Ts, r, k, hT, hr => by
    have ih := wfk_lamV_aux Ts (k + 1) (fun T h => hT T (List.mem_cons_of_mem _ h))
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hr)
    show (EngineLam.wfk k T && EngineLam.wfk (k + 1) (Gen.lamV Ts r)) = true
    rw [wfk_mono (Nat.zero_le k) (hT T List.mem_cons_self), ih]; rfl

/-- `wfk 0 (lamV Ts r)` from closed types and `r` scoped under the telescope -/
theorem wfk_lamV (Ts : List Expr) {r : Expr} (hT : ∀ T ∈ Ts, EngineLam.wfk 0 T = true)
    (hr : EngineLam.wfk Ts.length r = true) : EngineLam.wfk 0 (Gen.lamV Ts r) = true :=
  wfk_lamV_aux Ts 0 hT (by simpa using hr)

theorem wfk_piV' (Ts : List Expr) {S : Expr} (hT : ∀ T ∈ Ts, EngineLam.wfk 0 T = true)
    (hS : EngineLam.wfk 0 S = true) : EngineLam.wfk 0 (piV Ts S) = true := wfk_piV Ts hT hS

theorem ecl_stmt (t : Thm) (hT : ∀ T ∈ t.Ts, ecl T = true) (hS : ecl t.S = true)
    (hl : ecl t.lhs = true) (hr : ecl t.rhs = true) (hu : lcl t.u = true) : ecl t.stmt = true := by
  unfold Thm.stmt
  refine ecl_piV _ hT ?_
  simp [eqE, ecl, hS, hl, hr, hu]

theorem wfk_piV_aux : ∀ (Ts : List Expr) {B : Expr} (k : Nat), (∀ T ∈ Ts, EngineLam.wfk 0 T = true) →
    EngineLam.wfk (k + Ts.length) B = true → EngineLam.wfk k (piV Ts B) = true
  | [], _, k, _, hr => by simpa [piV, piN] using hr
  | T :: Ts, B, k, hT, hr => by
    have ih := wfk_piV_aux Ts (k + 1) (fun T h => hT T (List.mem_cons_of_mem _ h))
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hr)
    show (EngineLam.wfk k T && EngineLam.wfk (k + 1) (piV Ts B)) = true
    rw [wfk_mono (Nat.zero_le k) (hT T List.mem_cons_self), ih]; rfl

theorem wfk_stmt (t : Thm) (hT : ∀ T ∈ t.Ts, EngineLam.wfk 0 T = true)
    (hS : EngineLam.wfk t.Ts.length t.S = true)
    (hl : EngineLam.wfk t.Ts.length t.lhs = true) (hr : EngineLam.wfk t.Ts.length t.rhs = true) :
    EngineLam.wfk 0 t.stmt = true := by
  unfold Thm.stmt
  refine wfk_piV_aux _ 0 hT ?_
  simp [eqE, EngineLam.wfk, hS, hl, hr]

end Bridge.Close
