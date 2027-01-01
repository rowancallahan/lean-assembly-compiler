-- SPDX-License-Identifier: GPL-2.0-only
import Deliver
/-! # A trap from beginning to end: `deliver_exception` in the model is `trap` in Level.lean -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {t s : St} {ip : BitVec 64} {l l' : Level.State U} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
/-- what the model keeps for itself, and the cache -/
def unseen (r : Register) : Bool := match r with
  | .ptc | .sw_return_rip => true
  | r => kept r
theorem seen {r : Register} (h : unseen r = false) : kept r = false := by cases r <;> first | rfl | (exact absurd h (by decide))
/-- `s` is `t` but for that -/
structure Like (t s : St) : Prop where
  mem : s.mem = t.mem
  rest : ∀ r, unseen r = false → s.regs r = t.regs r
theorem Like.tables (k : Like t s) : s.tables = t.tables := by
  have gt : (fun q => s.get q 8) = fun q => t.get q 8 := by funext q; exact get_same 8 q fun i _ => by rw [k.mem]
  simp only [St.tables, k.rest .CR3 rfl, k.rest .has_page1gb rfl, gt]
theorem Like.rf (k : Like t s) : s.rf = t.rf := by
  simp only [St.rf, k.rest .CF rfl, k.rest .PF rfl, k.rest .AF rfl, k.rest .ZF rfl, k.rest .SF rfl, k.rest .TF rfl, k.rest .IF_flag rfl, k.rest .DF rfl, k.rest .OF rfl, k.rest .IOPL rfl, k.rest .NT rfl, k.rest .RF rfl, k.rest .AC_flag rfl, k.rest .VIF rfl, k.rest .VIP rfl, k.rest .ID rfl]
theorem Like.shows (k : Like t s) (m : t.regs .cur_mode = .LongMode) (h : Shows t ip l) : Shows s ip l := by
  have m' : s.regs .cur_mode = .LongMode := by rw [k.rest _ rfl]; exact m
  have f := (flags_are t _ m).1 h.flags
  have sg {i : Nat} {g : Level.Seg} (q : SegIs t i g) : SegIs s i g := by rw [SegIs, k.rest _ rfl, k.rest _ rfl]; exact q
  exact { rip := h.rip, cs := by rw [k.rest _ rfl]; exact h.cs, ss := by rw [k.rest _ rfl]; exact h.ss, rsp := by rw [gpr, k.rest _ rfl]; exact h.rsp
          flags := by rw [flags_are _ _ m', k.rf]; exact f
          ring := by rw [k.rest _ rfl]; exact h.ring
          mem := by rw [k.mem]; exact h.mem
          cr0 := by rw [k.rest _ rfl]; exact h.cr0
          cr3 := by rw [k.rest _ rfl]; exact h.cr3
          cr4 := by rw [k.rest _ rfl]; exact h.cr4
          efer := by rw [k.rest _ rfl]; exact h.efer
          gdt := by rw [k.rest _ rfl, k.rest _ rfl]; exact h.gdt
          idt := by rw [k.rest _ rfl, k.rest _ rfl]; exact h.idt
          tss := by rw [k.rest _ rfl, k.rest _ rfl]; exact h.tss
          dr7 := by rw [k.rest _ rfl]; exact h.dr7
          ds := sg h.ds, es := sg h.es, fs := sg h.fs, gs := sg h.gs }
theorem Like.ours (k : Like t s) (o : Ours t l phys tlo thi free) (kn : Known t.tables (s.regs .ptc)) : Ours s l phys tlo thi free := by
  have q := o.plain
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [k.tables]; exact kn, by rw [k.rest _ rfl]; exact o.quiet, by rw [k.rest _ rfl]; exact o.big, o.few, o.closed⟩
  all_goals rw [k.rest _ rfl]
  all_goals first | exact q.ept | exact q.a20 | exact q.vmx | exact q.paging | exact q.long | exact q.nx | exact q.four | exact q.pcid | exact q.mode | exact q.free
/-- the flags with RF -/
def withRF (l : Level.State U) : Level.State U := { l with at' := { l.at' with flags := l.at'.flags ||| 0x10000 } }
theorem rf_set (t : St) : (t.set .RF 1#1).rf = t.rf ||| 0x10000#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [St.rf, same, other, ne_eq, reduceCtorEq, not_false_eq_true, BitVec.getLsbD_or]
  simp only [upd, upd1, hj, ite_true]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ 22 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h22
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    have c : ∀ j, j < 64 → 22 ≤ j → (0x10000#64).getLsbD j = false ∧ (0#64).getLsbD j = false := by decide
    have n (k : Nat) (hk : k < 22) : (j = k) = False := by simp; omega
    have n' : ¬ (12 ≤ j ∧ j < 12 + (13 - 12 + 1)) := by omega
    simp only [n, n', c j hj h22, Nat.reduceLT, ite_false, Bool.or_false]
  all_goals simp [-BitVec.getLsbD_eq_getElem]
/-- the state of Level.lean as the trap finds it: with RF, if it is a fault that sets it -/
def armed (l : Level.State U) (n : Nat) (kind : EventKind) : Level.State U := if sets n kind = true then withRF l else l
theorem rf_shows (m : t.regs .cur_mode = .LongMode) (h : Shows t ip l) : Shows (t.set .RF 1#1) ip (withRF l) := by
  have f := (flags_are t _ m).1 h.flags
  have o : ∀ r, (Register.RF ≠ r) → (t.set .RF 1#1).regs r = t.regs r := fun r k => other _ _ _ k
  have sg {i : Nat} {g : Level.Seg} (q : SegIs t i g) : SegIs (t.set .RF 1#1) i g := by rw [SegIs, o _ (by decide), o _ (by decide)]; exact q
  exact { rip := h.rip, cs := by rw [o _ (by decide)]; exact h.cs, ss := by rw [o _ (by decide)]; exact h.ss, rsp := by rw [gpr, o _ (by decide)]; exact h.rsp
          flags := by rw [flags_are _ _ (by rw [o _ (by decide)]; exact m), rf_set, BitVec.toNat_or, f]; rfl
          ring := by rw [o _ (by decide)]; exact h.ring
          mem := h.mem
          cr0 := by rw [o _ (by decide)]; exact h.cr0
          cr3 := by rw [o _ (by decide)]; exact h.cr3
          cr4 := by rw [o _ (by decide)]; exact h.cr4
          efer := by rw [o _ (by decide)]; exact h.efer
          gdt := by rw [o _ (by decide), o _ (by decide)]; exact h.gdt
          idt := by rw [o _ (by decide), o _ (by decide)]; exact h.idt
          tss := by rw [o _ (by decide), o _ (by decide)]; exact h.tss
          dr7 := by rw [o _ (by decide)]; exact h.dr7
          ds := sg h.ds, es := sg h.es, fs := sg h.fs, gs := sg h.gs }
theorem rf_ours (o : Ours t l phys tlo thi free) : Ours (t.set .RF 1#1) (withRF l) phys tlo thi free := by
  have h : Sit t.tables (t.set .RF 1#1) := Sit.set ⟨rfl, o.plain, o.known, o.quiet⟩ .RF _ rfl
  exact ⟨h.plain, by rw [h.tables]; exact h.known, h.quiet, by rw [other _ _ _ (by decide)]; exact o.big, o.few, o.closed⟩
theorem ready {n : Nat} {kind : EventKind} (S : Set' t s n kind) (h : Shows t ip l) (o : Ours t l phys tlo thi free) : (Shows s ip (armed l n kind)) ∧ (Ours s (armed l n kind) phys tlo thi free) := by
  have rf := S.rf
  unfold armed
  by_cases k : sets n kind = true
  · rw [ite_eq_left k] at rf ⊢
    have L : Like (t.set .RF 1#1) s := ⟨S.mem, fun r hr => by
      by_cases e : Register.RF = r
      · subst e; rw [rf, same]
      · rw [other _ _ _ e]; exact S.rest r (seen hr) (Ne.symm e)⟩
    exact ⟨L.shows (by rw [other _ _ _ (by decide)]; exact o.plain.mode) (rf_shows o.plain.mode h), L.ours (rf_ours o) (by rw [S.rest .ptc rfl (by decide), ← other .RF .ptc (s := t) 1#1 (by decide)]; exact (rf_ours o).known)⟩
  · rw [ite_eq_right k] at rf ⊢
    have L : Like t s := ⟨S.mem, fun r hr => by
      by_cases e : r = Register.RF
      · subst e; exact rf
      · exact S.rest r (seen hr) e⟩
    exact ⟨L.shows o.plain.mode h, L.ours o (by rw [S.rest .ptc rfl (by decide)]; exact o.known)⟩
/-- no delivery is under way -/
structure Calm (t : St) : Prop where
  deep : t.regs .exception_depth = (0 : Nat)
  next : (t.regs .next_event_type = none) ∧ (t.regs .next_event_injected = false)
/-- **a trap, from beginning to end**: event `n` of any kind (a fault, `int n`, an interrupt) is delivered in the model as `trap` in Level.lean says -/
theorem trap_delivered (h : Shows t ip l) (o : Ours t l phys tlo thi free) (ca : Calm t) (n : Nat) (hn : n < 256) (err : BitVec 32) (kind : EventKind) (ai : l.rights.idt % 8 = 0) (ag : l.rights.gdt % 8 = 0) (at' : (l.rights.tss + 4) % 8 = 0) (aw : Away l n tlo thi)
    (g : Level.trap (armed l n kind) (causeOf kind) n t.back.toNat (if coded n kind then some err.toNat else none) = .goes l') :
    Runs (deliver_exception n err kind) (fun _ u => (Shows u (u.regs .RIP) l') ∧ (Ours u l' phys tlo thi free) ∧ (Calm u) ∧ (∀ r, lifted r = false → kept r = false → u.regs r = t.regs r)) (fun _ _ => False) t := by
  refine deliver 64 n err kind _ _ o.plain (.inl ca.deep) ca.next.1 ca.next.2 fun s S => ?_
  obtain ⟨h', o'⟩ := ready S h o
  have bk : s.back = t.back := by unfold St.back; rw [S.rest _ rfl (by decide), S.rest _ rfl (by decide)]
  have same' : ((armed l n kind).rights = l.rights) ∧ (Away (armed l n kind) n tlo thi) := by unfold armed; split <;> exact ⟨rfl, aw⟩
  refine mono (trap_agrees h' o' n hn err kind (by rw [same'.1]; exact ai) (by rw [same'.1]; exact ag) (by rw [same'.1]; exact at') same'.2 (by rw [bk]; exact g)) (fun _ u hu => ?_) (fun _ _ f => f.elim)
  obtain ⟨u1, u2, u3⟩ := hu
  have L : Like u ((u.set .vectoring_info 0#32).set .exception_depth (0 : Nat)) := ⟨rfl, fun r hr => by rw [other _ _ _ (not_kept (seen hr) _ rfl), other _ _ _ (not_kept (seen hr) _ rfl)]⟩
  refine ⟨?_, L.ours u2 (by rw [other _ _ _ (by decide), other _ _ _ (by decide)]; exact u2.known), ⟨by rw [same], by rw [other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide), u3 _ rfl, u3 _ rfl]; exact S.calm⟩, fun r h1 h2 => ?_⟩
  · rw [L.rest _ rfl]; exact L.shows u2.plain.mode u1
  · rw [other _ _ _ (not_kept h2 _ rfl), other _ _ _ (not_kept h2 _ rfl), u3 _ h1]
    exact S.rest _ h2 (by rintro rfl; cases h1)
end Runs
