-- SPDX-License-Identifier: GPL-2.0-only
import Rounded
/-! # Where the memory and BOSS lie, when a process goes on
At record 9 the cells 7 and 8 of `sys` say what the base wrote down at the start. -/
set_option autoImplicit false
namespace Sys
open Base
/-- records as `sys` gives them while programs run leave alone what must stay -/
theorem records_stay {s : State} {x : List UInt8} (w0 : ∀ (j : Nat), j < 4 → Right s.mem j) (n : Nat) : ∀ (l : List Rec) (t : State), l.length = n → (∀ r ∈ l, (r.1.toNat < 256) ∧ (Fit ALL x r)) → Exec (l.flatMap enc) s t → ∀ (i : Nat), Extra i → t.mem i = s.mem i := by
  induction n with
  | zero =>
    intro l t hl _ b; have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; exact after_nil (Q := fun t => ∀ (i : Nat), Extra i → t.mem i = s.mem i) (fun _ _ => rfl) t b
  | succ n ih =>
    intro l u hl hr bo
    obtain ⟨l', r, rfl⟩ : ∃ l' r, l = l' ++ [r] := ⟨l.dropLast, l.getLast (by intro e; subst e; simp at hl), (List.dropLast_concat_getLast _).symm⟩
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at bo; obtain ⟨t, h1, ob⟩ := exec_snoc bo
    have hl' : l'.length = n := by simpa using hl
    have wt := records_right w0 n l' t hl' (fun q hq => hr q (List.mem_append_left _ hq)) h1
    have st := ih l' t hl' (fun q hq => hr q (List.mem_append_left _ hq)) h1
    obtain ⟨hk, f⟩ := hr r (by simp); obtain ⟨k, a, b, c⟩ := r; obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b c; rw [e1, e2, e3, e4] at ob; dsimp only at hk
    rw [Nat.mod_eq_of_lt (show k.toNat < 4294967296 by omega)] at ob
    exact fun i hi => (extra_kept hk f wt ob i hi).trans (st i hi)
/-- **the cells 7 and 8 at record 9** -/
theorem nine_cells {M : Mem} {B T R : Nat} {D : Nat → Nat → List UInt8} {s t : State} (hB : B + 0x200000 < 18446744073709551616) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) (S : Stage M B T R D s)
    {o c o' : List UInt8} (e : m s.next = o ++ (c ++ o')) (q : o.length % 16 = 0) (lc : c.length = 16) (x : Exec o s t) (k9 : field c 0 3 = 9) : (n8 t.mem (CEL + 56) = B) ∧ (n8 t.mem (CEL + 64) = T) := by
  have fine : ∃ (r : Rec), (c = enc r) ∧ (Fine (goes (g s.next 4).toNat) r) ∧ (r.1 = 3 → r.2.1.toNat % 4294967296 = 0 → o' = []) := by
    rcases m_shut s.next with ⟨l, e1, h⟩ | ⟨p, z, ⟨l, e1, h⟩, fz, e2⟩
    · obtain ⟨l1, r, l2, rfl, _, ec, _⟩ := nth_record (e1.symm.trans e) q lc
      obtain ⟨f, n⟩ := h r (by simp); exact ⟨r, ec, f, fun a b => absurd b (n a)⟩
    · have e3 : (l ++ [z]).flatMap enc = o ++ (c ++ o') := by rw [← e, e2, e1]; simp
      obtain ⟨l1, r, l2, el, _, ec, eo⟩ := nth_record e3 q lc
      rcases List.eq_nil_or_concat l2 with rfl | ⟨l3, y, rfl⟩
      · obtain ⟨_, rz⟩ := List.append_inj' el rfl; cases rz; exact ⟨_, ec, fz, fun _ _ => eo⟩
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at el; obtain ⟨el, _⟩ := List.append_inj' el rfl
        obtain ⟨f, n⟩ := h r (by rw [el]; simp); exact ⟨r, ec, f, fun a b => absurd b (n a)⟩
  obtain ⟨⟨k, a, b, n⟩, ec, ⟨hk, _, _, f9⟩, _⟩ := fine; obtain ⟨e4, _, _, _⟩ := field_enc k a b n
  dsimp only at hk f9
  have go := f9 (UInt64.toNat_inj.1 (show k.toNat = 9 by rw [ec, e4] at k9; omega))
  have no : ∀ {E : Mem → Prop} {Z : Prop} {L : Sandbox.Rights} {d : Nat} {C : Prop}, Good E Z L D d s → ¬ goes (n8 s.mem (CEL + 32)) → C := fun G h => (h (by have c := cell G 4 (by decide); rw [← show (g s.next 4).toNat = n8 s.mem (CEL + 32) from c]; exact go)).elim
  cases S with
  | begins G f => exact no G (by rw [f]; unfold goes; decide)
  | first d G f => exact no G (by rw [f]; unfold goes; decide)
  | tables d i _ G f => exact no G (by rw [f]; unfold goes; decide)
  | gates d G f => exact no G (by rw [f]; unfold goes; decide)
  | search d G f => exact no G (by rcases f with f | f <;> rw [f] <;> unfold goes <;> decide)
  | mark d G f => exact no G (by rw [f]; unfold goes; decide)
  | limits d G f => exact no G (by rw [f]; unfold goes; decide)
  | runs d L G =>
    have who : (g s.next 14).toNat ≤ 3 := by rw [cell G 14 (by decide)]; exact G.inv.who
    have w : ∀ (j : Nat), j < 4 → Right s.mem j := fun j hj => right_of hB hR hr _ G.inv.more.1 j hj
    obtain ⟨l, el, hl⟩ := goes_tame who go
    obtain ⟨l1, r, l2, rfl, eo, _, _⟩ := nth_record (el.symm.trans e) q lc
    have st := records_stay w l1.length l1 t rfl (fun r hr => hl r (List.mem_append_left _ hr)) (by rw [← eo]; exact x)
    have E := G.inv.more.1.1
    exact ⟨(n8_same fun i h1 h2 => st i (by unfold Extra; unfold CEL at h1 h2; omega)).trans E.1, (n8_same fun i h1 h2 => st i (by unfold Extra; unfold CEL at h1 h2; omega)).trans E.2.1⟩
end Sys
namespace Sand
open Asm Base
variable [P : Progs] [F : Firm] {d : Disks} {c : Cpu}
theorem Head.cells {s t : Sys.State} {o r : List UInt8} {p : Nat} (h : Head s d c t o r p) (b : Sys.Start s) (k9 : nat4 r 12 = 9) : (Sys.n8 (view c.mem) (Sys.CEL + 56) = Sys.n8 s.mem 0x1300010) ∧ (Sys.real (view c.mem) = Sys.n8 s.mem 0x1300018) := by
  have l16 : 16 ≤ r.length := by
    have := h.even'; rcases Nat.eq_zero_or_pos r.length with z | z
    · rw [List.eq_nil_of_length_eq_zero z] at k9; cases k9
    · omega
  have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
  have w : Sys.m t.next = o ++ (r.take 16 ++ r.drop 16) := by rw [h.whole, List.take_append_drop]
  exact Sys.nine_cells b.2.2.2 (show Sys.Real s = Sys.n8 s.mem 0x1300018 from rfl) b.2.2.1 (Sys.always h.rounds b) w h.even lc h.done (by rw [field_nat r 3 (by decide)]; exact k9)
end Sand
