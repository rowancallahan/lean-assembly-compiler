-- SPDX-License-Identifier: GPL-2.0-only
import Asking
/-! # What the records of a round did, and what the disk said
`Heeds`: as `Log` (Asking.lean), and besides: no process runs in these records; what the disk says to a read, a write or a flush is 0 or -5; and -5 to a read or a write has a reason, `bad`. The machine does this (`lap`, Lap.lean); there `bad` says that the firmware has answered with an error, or that the disk is one in the old IDE mode. -/
set_option autoImplicit false
namespace Sys
/-- `D`: our disk; `l`: the orders that it gets -/
inductive Heeds (bad : Prop) (D : Nat) : List UInt8 → State → State → List Files.Order → Prop where
  | nil (s : State) : Heeds bad D [] s s []
  | snoc {o c : List UInt8} {s t u : State} {l : List Files.Order} : Heeds bad D o s t l → c.length = 16 → field c 0 3 ≠ 9 → Obeys (fun _ _ _ => True) (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u →
      ((field c 0 3 = 15 ∨ field c 0 3 = 6) → said u ≠ 0 → bad) → ((field c 0 3 = 15 ∨ field c 0 3 = 6 ∨ field c 0 3 = 14) → said u = 0 ∨ said u = 2 ^ 64 - 5) →
      Heeds bad D (o ++ c) s u (l ++ order D (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t)
theorem Heeds.log {bad : Prop} {D : Nat} {o : List UInt8} {s t : State} {l : List Files.Order} (h : Heeds bad D o s t l) : Log (fun _ _ _ => True) D o s t l := by
  induction h with
  | nil => exact .nil _
  | snoc _ lc _ q _ _ ih => exact .snoc ih lc q
/-- what has gone wrong stays so -/
theorem Heeds.later {bad bad' : Prop} (le : bad → bad') {D : Nat} {o : List UInt8} {s t : State} {l : List Files.Order} (h : Heeds bad D o s t l) : Heeds bad' D o s t l := by
  induction h with
  | nil => exact .nil _
  | snoc _ lc n q w z ih => exact .snoc ih lc n q (fun a b => le (w a b)) z
/-- the last record, as `log_rcd`; `K`: its kind -/
theorem heeds_rcd {bad : Prop} {D : Nat} {x o : List UInt8} {s t : State} {l : List Files.Order} {k a b c : UInt64} (h : Heeds bad D (rcd x k a b c o) s t l) :
    ∃ (v : State) (l' : List Files.Order), (Heeds bad D o s v l') ∧ (let K := k.toNat % 4294967296; (K ≠ 9) ∧ (Obeys (fun _ _ _ => True) K (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t) ∧
      ((K = 15 ∨ K = 6) → said t ≠ 0 → bad) ∧ ((K = 15 ∨ K = 6 ∨ K = 14) → said t = 0 ∨ said t = 2 ^ 64 - 5) ∧ (l = l' ++ order D K (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v)) := by
  rw [rcd_eq] at h; generalize e : o ++ enc (k, a, b, c) = w at h; cases h with
  | nil => have := congrArg List.length e; rw [List.length_append, enc_length] at this; simp at this
  | snoc h1 h2 h3 h4 h5 h6 =>
    obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [enc_length, h2]); subst e1; subst e2
    obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b c; rw [f1, f2, f3, f4] at h4; rw [f1] at h3 h5 h6; rw [f1, f2, f3, f4]; exact ⟨_, _, h1, h3, h4, h5, h6, rfl⟩
theorem heeds_nil {bad : Prop} {D : Nat} {s t : State} {l : List Files.Order} (h : Heeds bad D [] s t l) : t = s ∧ l = [] := log_nil h.log
end Sys
