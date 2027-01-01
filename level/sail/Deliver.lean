-- SPDX-License-Identifier: GPL-2.0-only
import Up
/-! # The whole delivery: what the model does around the way up -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {t : St} {ip : BitVec 64} {l l' : Level.State U} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
theorem caught {α : Type} (m : SailM α) (h : X86S.exception → SailM α) (Q : α → St → Prop) (E : X86S.exception → St → Prop) (s : St) : Runs (sailTryCatch m h) Q E s ↔ Runs m Q (fun e u => Runs (h e) Q E u) s := by
  induction m generalizing s with
  | pure a => exact Iff.rfl
  | impure c k ih =>
    rcases c with (e | e) | n
    · cases e <;> exact Iff.rfl
    · cases e <;> first | exact Iff.rfl | exact ih _ _
    · exact and_congr_right fun _ => forall_congr' fun c => ih c _
/-- what the model keeps for itself of a delivery; nothing of it can the program see -/
def kept (r : Register) : Bool := match r with
  | .event_delivered | .ss_shadow | .sti_shadow | .next_event_type | .next_event_injected | .exception_depth | .delivering_exc_class | .vectoring_info | .vectoring_err | .vectoring_len => true
  | _ => false
/-- is this one of the faults before which the processor sets RF in the flags for the stack -/
def sets (n : Nat) (kind : EventKind) : Bool := kind == .EV_Exception && is_fault_class n
def classOf (n : Nat) (kind : EventKind) : ExceptionClass := if (kind == .EV_Exception) = true then classify_exception n else .EC_Benign
/-- `s` is `t`, ready for the way up -/
structure Set' (t s : St) (n : Nat) (kind : EventKind) : Prop where
  mem : s.mem = t.mem
  rf : s.regs .RF = if sets n kind = true then 1#1 else t.regs .RF
  rest : ∀ r, kept r = false → r ≠ .RF → s.regs r = t.regs r
  deep : s.regs .exception_depth = (1 : Nat)
  cls : s.regs .delivering_exc_class = classOf n kind
  calm : (s.regs .next_event_type = none) ∧ (s.regs .next_event_injected = false)
theorem either {c A B : Prop} [Decidable c] (h1 : c → A) (h2 : ¬ c → B) : if c then A else B := by split <;> simp_all
theorem not_kept {r : Register} (h : kept r = false) (q : Register) (k : kept q = true) : ¬ (q = r) := by rintro rfl; rw [k] at h; cases h
local macro "set_ready" f:ident z:ident : tactic => `(tactic| (
  refine ⟨rfl, by simp [sets, $f:ident], ?_, by simp [$z:ident], by simp [classOf], by simp⟩
  intro r h h2
  simp only [other, ne_eq, not_false_eq_true, not_kept h .event_delivered rfl, not_kept h .ss_shadow rfl, not_kept h .sti_shadow rfl, not_kept h .next_event_type rfl, not_kept h .next_event_injected rfl, not_kept h .exception_depth rfl,
    not_kept h .delivering_exc_class rfl, not_kept h .vectoring_info rfl, not_kept h .vectoring_err rfl, not_kept h .vectoring_len rfl, show ¬ (Register.RF = r) from fun e => h2 e.symm]))
set_option maxHeartbeats 4000000 in
/-- **one delivery**: it is the way up, and if that fails with a fault, the delivery of this fault. It may be the first one, or the second one after one of the harmless kind (`int n`, an interrupt) -/
theorem deliver (fuel : Nat) (n : Nat) (err : BitVec 32) (kind : EventKind) (Q E) (p : Plain t) (z : (t.regs .exception_depth = (0 : Nat)) ∨ ((t.regs .exception_depth = (1 : Nat)) ∧ (t.regs .delivering_exc_class = .EC_Benign)))
    (nt : t.regs .next_event_type = none) (ni : t.regs .next_event_injected = false)
    (k : ∀ s, Set' t s n kind → Runs (deliver_exception_ia32e n err kind) (fun _ u => Q () ((u.set .vectoring_info 0#32).set .exception_depth (0 : Nat)))
      (fun e u => ∃ n2 err2, (e = .Fault (n2, err2)) ∧ (0 < fuel) ∧ ∀ r, ((kind = .EV_Exception ∧ n = 1) ∨ r = none) →
        Runs (deliver_exception_fuel (fuel - 1) n2 err2 .EV_Exception) Q E ((u.set .cur_cpl (t.regs .cur_cpl)).set .sw_return_rip r)) s) : Runs (deliver_exception_fuel fuel n err kind) Q E t := by
  rw [deliver_exception_fuel]
  have z1 : ¬ (2 ≤ t.regs .exception_depth) := by rcases z with z | z <;> first | (rw [z]; decide) | (rw [z.1]; decide)
  have done {s : St} (h : Set' t s n kind) (G : X86S.exception → SailM Bool)
      (hG : ∀ n2 err2 u, 0 < fuel → (∀ r, ((kind = .EV_Exception ∧ n = 1) ∨ r = none) → Runs (deliver_exception_fuel (fuel - 1) n2 err2 .EV_Exception) Q E ((u.set .cur_cpl (t.regs .cur_cpl)).set .sw_return_rip r)) →
        Runs (G (.Fault (n2, err2))) (fun a t => if a = true then Q PUnit.unit (t.set .exception_depth (0 : Nat)) else Q () t) E u) :
      Runs (deliver_exception_ia32e n err kind) (fun _ t => Q PUnit.unit ((t.set .vectoring_info zeros).set .exception_depth (0 : Nat))) (fun e u => Runs (G e) (fun a t => if a = true then Q PUnit.unit (t.set .exception_depth (0 : Nat)) else Q () t) E u) s :=
    mono (k s h) (fun _ _ h => h) fun e u ⟨n2, err2, he, hf, g⟩ => by subst he; exact hG n2 err2 u hf g
  rcases z with z | ⟨z, zb⟩
  · cases kind
    · by_cases f : is_fault_class n = true
      · simp [bind', ite', p.vmx, z, nt, ni, caught, deliver_exception_inner, p.mode, p.long, f]
        refine either (fun q => ?_) (fun _ => ?_)
        · have n1 : n = 1 := by simp at q; exact q.2
          refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g _ (.inl ⟨rfl, n1⟩)
        · refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g none (.inr rfl)
      · simp [bind', ite', p.vmx, z, nt, ni, caught, deliver_exception_inner, p.mode, p.long, f]
        refine either (fun q => ?_) (fun _ => ?_)
        · have n1 : n = 1 := by simp at q; exact q.2
          refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g _ (.inl ⟨rfl, n1⟩)
        · refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g none (.inr rfl)
    · simp [bind', ite', p.vmx, z, nt, ni, caught, deliver_exception_inner, p.mode, p.long]
      refine done ?_ _ fun n2 err2 u hf g => ?_
      · set_ready z z
      · simp [bind', ite', hf]; exact g none (.inr rfl)
    · simp [bind', ite', p.vmx, z, nt, ni, caught, deliver_exception_inner, p.mode, p.long]
      refine done ?_ _ fun n2 err2 u hf g => ?_
      · set_ready z z
      · simp [bind', ite', hf]; exact g none (.inr rfl)
  · cases kind
    · by_cases f : is_fault_class n = true
      · simp [bind', ite', p.vmx, z, zb, nt, ni, caught, deliver_exception_inner, p.mode, p.long, f]
        refine either (fun q => ?_) (fun _ => ?_)
        · have n1 : n = 1 := by simp at q; exact q.2
          refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g _ (.inl ⟨rfl, n1⟩)
        · refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g none (.inr rfl)
      · simp [bind', ite', p.vmx, z, zb, nt, ni, caught, deliver_exception_inner, p.mode, p.long, f]
        refine either (fun q => ?_) (fun _ => ?_)
        · have n1 : n = 1 := by simp at q; exact q.2
          refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g _ (.inl ⟨rfl, n1⟩)
        · refine done ?_ _ fun n2 err2 u hf g => ?_
          · set_ready f z
          · simp [bind', ite', hf]; exact g none (.inr rfl)
    · simp [bind', ite', p.vmx, z, zb, nt, ni, caught, deliver_exception_inner, p.mode, p.long]
      refine done ?_ _ fun n2 err2 u hf g => ?_
      · set_ready z z
      · simp [bind', ite', hf]; exact g none (.inr rfl)
    · simp [bind', ite', p.vmx, z, zb, nt, ni, caught, deliver_exception_inner, p.mode, p.long]
      refine done ?_ _ fun n2 err2 u hf g => ?_
      · set_ready z z
      · simp [bind', ite', hf]; exact g none (.inr rfl)
end Runs
