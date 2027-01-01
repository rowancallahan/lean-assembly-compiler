-- SPDX-License-Identifier: GPL-2.0-only
import X86S.FetchExecute
/-! # What a piece of the model sail-x86 does to registers and memory
The model is a tree of effects, without a state. Here it gets one: all its registers, and a byte at each real address. All memory is plain memory: a read never fails. -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
structure St where
  regs : (r : Register) → RegisterType r
  mem : BitVec 64 → BitVec 8
def St.set (s : St) (r : Register) (x : RegisterType r) : St := { s with regs := fun q => if h : r = q then h ▸ x else s.regs q }
/-- `n` bytes at `a`, the low one first -/
def St.get (s : St) (a : BitVec 64) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => ((s.get (a + 1) n) ++ s.mem a).cast (by omega)
def St.put (s : St) (a : BitVec 64) (n : Nat) (x : BitVec (8 * n)) : St := { s with mem := fun q => if (q - a).toNat < n then x.extractLsb' (8 * (q - a).toNat) 8 else s.mem q }
/-- `Runs m Q E s`: from `s`, whatever is chosen where the model leaves a choice, `m` ends with an answer and a state for which `Q` holds, or with a fault for which `E` holds; no assertion of the model fails -/
def Runs {α : Type} : SailM α → (α → St → Prop) → (X86S.exception → St → Prop) → St → Prop
  | .pure a, Q, _, s => Q a s
  | .impure (.inr (n : Nat)) k, Q, E, s => (0 < n) ∧ ∀ c : Fin n, Runs (k c) Q E s
  | .impure (.inl (.error e)) _, _, E, s => match e with | .User x => E x s | _ => False
  | .impure (.inl (.ok e)) k, Q, E, s =>
    match e, k with
    | .regRead r _, k => Runs (k (s.regs r)) Q E s
    | .regWrite r _ x, k => Runs (k ()) Q E (s.set r x)
    | .memRead q, k => Runs (k (.ok (s.get q.address q.size, 0))) Q E s
    | .memWrite q x _, k => Runs (k (.ok ())) Q E (s.put q.address q.size x)
    | .memWriteAnnounce _, k => Runs (k ()) Q E s
    | _, _ => False
variable {α β : Type} {Q : β → St → Prop} {E : X86S.exception → St → Prop} {s : St}
theorem bind' (m : SailM α) (f : α → SailM β) (s : St) : Runs (m >>= f) Q E s ↔ Runs m (fun a t => Runs (f a) Q E t) E s := by
  change Runs (FreeM.bind m f) Q E s ↔ _
  induction m generalizing s with
  | pure a => simp [FreeM.bind, Runs]
  | impure c k ih =>
    rcases c with (e | e) | n
    · cases e <;> simp [FreeM.bind, Runs]
    · cases e <;> simp only [FreeM.bind, Runs] <;> exact ih _ _
    · simp only [FreeM.bind, Runs]; exact and_congr_right fun _ => forall_congr' fun c => ih c _
@[simp] theorem pure' (a : β) : Runs (pure a : SailM β) Q E s ↔ Q a s := Iff.rfl
/-- read a register, write one: by what `Runs` says. (As theorems they do not fit: the type of a register is hidden in `RegisterType`) -/
dsimproc read' (Runs _ _ _ _) := fun e => do
  let_expr Runs _ m q _ s := e | return .continue
  let_expr X86S.readReg r := m | return .continue
  return .visit (Lean.Expr.headBeta (Lean.mkApp2 q (Lean.mkApp2 (.const ``St.regs []) s r) s))
dsimproc write' (Runs _ _ _ _) := fun e => do
  let_expr Runs _ m q _ s := e | return .continue
  let_expr X86S.writeReg r x := m | return .continue
  return .visit (Lean.Expr.headBeta (Lean.mkApp2 q (.const ``PUnit.unit [1]) (Lean.mkApp3 (.const ``St.set []) s r x)))
@[simp] theorem throw' (e : X86S.exception) : Runs (sailThrow e : SailM β) Q E s ↔ E e s := Iff.rfl
@[simp] theorem same (r : Register) (x : RegisterType r) : (s.set r x).regs r = x := by simp [St.set]
@[simp] theorem other (r q : Register) (x : RegisterType r) (h : r ≠ q) : (s.set r x).regs q = s.regs q := by simp [St.set, h]
@[simp] theorem mem_set (r : Register) (x : RegisterType r) : (s.set r x).mem = s.mem := rfl
theorem mono {m : SailM α} {Q R : α → St → Prop} {E F : X86S.exception → St → Prop} {s : St} (h : Runs m Q E s) (i : ∀ a t, Q a t → R a t) (j : ∀ e t, E e t → F e t) : Runs m R F s := by
  induction m generalizing s with
  | pure a => exact i _ _ h
  | impure c k ih =>
    rcases c with (e | e) | n
    · cases e <;> simp_all [Runs]
    · cases e <;> simp only [Runs] at h ⊢ <;> first | exact ih _ h | exact h
    · exact ⟨h.1, fun c => ih _ (h.2 c)⟩
end Runs
