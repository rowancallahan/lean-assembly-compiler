/- TRIAL: what a companion of the headline could say for a program that comes from Lean's export. No structure, `Prod`, `Ev` or
set-theory model is in the conclusion: it is about `f`, a Lean function. `h.2.1` is the per-program kernel proof. -/
import Nano.Expr.EntrySrc
import Nano.Expr.NatUse
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial

theorem nano_lean_main {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile)
    (src : List UInt8) (o : List (String × X × X)) (f : List UInt8 → List UInt8)
    (h : (emitXs src = .ok o) ∧ (∀ input, Ev (progOf o) [.l input] mainX (.l (f input))))
    (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (hr : (compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
      (StartCorrect machine startState call compiled.code input) ∧ (memoryNeeded compiled input ≤ call.workLength) ∧
      ((f input).length ≤ call.outputLength)) :
    ∃ finishState, Finishes machine startState call (f input) finishState :=
  entrySrc H h.1 hr.1 (Nat.lt_of_le_of_lt hr.2.2.2.1.inputSmall (by decide)) hr.2.1 (noBig_of hr.2.2.1) (h.2 input) hr.2.2.2.1 hr.2.2.2.2.2 hr.2.2.2.2.1

/-- `if a == b then t else e`: both arms have a value, so no case split is needed while the term is read -/
theorem ev_iteEq {P : Prog} {env : List V} {l l1 l2 : List Nat} {T B I T' tr d a b t e : X} {x y : UInt64} {r1 r2 : V}
    (ha : Ev P env a (.w x)) (hb : Ev P env b (.w y)) (h1 : Ev P env t r1) (h2 : Ev P env e r2) :
    Ev P env (apps (.c "ite" l) [T, apps (.c "Eq" l1) [B, apps (.c "BEq.beq" l2) [T', I, a, b], tr], d, t, e])
      (if x == y then r1 else r2) := by
  by_cases h : (x == y) = true
  · rw [ite_eq_left h]; exact .iteT (h ▸ .eq ha hb) h1
  · have h' : (x == y) = false := by simpa using h
    rw [ite_eq_right h]; exact .iteF (h' ▸ .eq ha hb) h2

/-- the same for `if a < b then t else e` -/
theorem ev_iteLt {P : Prog} {env : List V} {l l1 : List Nat} {T T' I d a b t e : X} {x y : UInt64} {r1 r2 : V}
    (ha : Ev P env a (.w x)) (hb : Ev P env b (.w y)) (h1 : Ev P env t r1) (h2 : Ev P env e r2) :
    Ev P env (apps (.c "ite" l) [T, apps (.c "LT.lt" l1) [T', I, a, b], d, t, e]) (if x < y then r1 else r2) := by
  by_cases h : x < y
  · have h' : decide (x < y) = true := by simpa using h
    rw [ite_eq_left h]; exact .iteT (h' ▸ .lt ha hb) h1
  · have h' : decide (x < y) = false := by simpa using h
    rw [ite_eq_right h]; exact .iteF (h' ▸ .lt ha hb) h2

end Trial
#print axioms Trial.nano_lean_main
