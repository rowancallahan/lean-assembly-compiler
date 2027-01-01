-- SPDX-License-Identifier: GPL-2.0-only
import Write
import Bridge
/-! # A push, in the model and in Level.lean
What is written lies outside of the page tables: so every walk stays as it was, and so does what the cache may hold. -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {s t : St} {n : Level.Mem} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
/-- the tables of `t` are closed, as Level.lean says it -/
structure Shut (t : St) (n : Level.Mem) (phys tlo thi : Nat) (free : Nat → Nat → Bool) : Prop where
  same : Same t.mem n
  big : t.regs .has_page1gb = true
  few : phys ≤ 39
  closed : Level.closed phys tlo thi free n 4 t.tables.first.toNat ⟨0, true, true, true⟩ = true
/-- each table that a walk comes to lies between `tlo` and `thi` -/
theorem inside (h : Shut t n phys tlo thi free) (x : BitVec 64) {l : Nat} {T r : BitVec 64} (g : Reach t.tables x l T r) : (l ≤ 3) ∧ (T.toNat < 2 ^ 52) ∧ ∃ p, Level.closed phys tlo thi free n (l + 1) T.toNat p = true := by
  induction g with
  | top => exact ⟨by omega, by rw [show t.tables.first.toNat = _ from field _]; have := bits_lt 12 40 (t.regs .CR3).toNat; omega, _, h.closed⟩
  | down l T r _ o f ih =>
    obtain ⟨hl, ht, p, c⟩ := ih
    have bl := bits_lt (12 + 9 * (l + 1)) 9 x.toNat
    have e0 : (t.tables.at x (l + 1) T).toNat = Level.word n (T.toNat + Level.bits (12 + 9 * (l + 1)) 9 x.toNat * 8) := by
      have := index x T (l + 1) hl ht
      rw [← this]; exact word_eq h.same _ (by omega)
    rw [Level.closed] at c
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at c
    have c := c.2 _ bl
    rw [← e0] at c
    generalize t.tables.at x (l + 1) T = e at *
    have h0 : Level.bit 0 e.toNat = true := by rw [← access_eq _ _ (by omega)]; exact o.1
    have f' : ¬ (l + 1 = 0 ∨ (Level.bit 7 e.toNat = true ∧ l + 1 ≤ 2)) := by
      have := leaf_false f; rwa [access_eq e 7 (by omega)] at this
    simp only [h0, Bool.not_true, Bool.false_or] at c
    rw [ite_eq_right f'] at c
    have b := bits_lt 12 40 e.toNat
    refine ⟨by omega, by rw [field]; omega, _, by rw [field]; exact (Bool.and_eq_true _ _ ▸ c).2⟩
/-- `t'` has the same bytes as `t` between `tlo` and `thi`, and the same cr3 -/
structure Alike (t t' : St) (tlo thi : Nat) : Prop where
  first : t'.tables.first = t.tables.first
  big : t'.tables.big = t.tables.big
  mem : ∀ (q : BitVec 64), tlo ≤ q.toNat → q.toNat < thi → t'.mem q = t.mem q
theorem get_same : ∀ (k : Nat) (a : BitVec 64), (∀ i, i < k → t.mem (a + BitVec.ofNat 64 i) = s.mem (a + BitVec.ofNat 64 i)) → t.get a k = s.get a k := by
  intro k a h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [get_bit, get_bit, h (i / 8) (by omega)]
theorem at_same (h : Shut s n phys tlo thi free) (e : Alike s t tlo thi) {x : BitVec 64} {l : Nat} {T r : BitVec 64} (g : Reach s.tables x l T r) : t.tables.at x l T = s.tables.at x l T := by
  obtain ⟨hl, ht, p, c⟩ := inside h x g
  have bl := bits_lt (12 + 9 * l) 9 x.toNat
  have i := index x T l hl ht
  rw [Level.closed] at c
  have c := (Bool.and_eq_true _ _ ▸ c).1
  simp only [decide_eq_true_eq] at c
  refine get_same 8 _ fun j hj => ?_
  have : (place x l T + BitVec.ofNat 64 j).toNat = (place x l T).toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact e.mem _ (by omega) (by omega)
theorem good_same (e : Alike s t tlo thi) (l : Nat) (y : BitVec 64) : t.tables.good l y ↔ s.tables.good l y := by simp only [Tables.good, e.big]
theorem reach_same (h : Shut s n phys tlo thi free) (e : Alike s t tlo thi) {x : BitVec 64} {l : Nat} {T r : BitVec 64} (g : Reach s.tables x l T r) : Reach t.tables x l T r := by
  induction g with
  | top => rw [← e.first]; exact .top
  | down l T r g o f ih =>
    have a := at_same h e g
    have := Reach.down l T r ih (by rw [a]; exact (good_same e _ _).2 o) (by rw [a]; exact f)
    rwa [a] at this
theorem ends_same (h : Shut s n phys tlo thi free) (e : Alike s t tlo thi) {x : BitVec 64} {l : Nat} {T r q r' : BitVec 64} {d : Bool} (k : Ends s.tables x l T r q r' d) (g : Reach s.tables x l T r) : Ends t.tables x l T r q r' d := by
  induction k with
  | page l T r o f =>
    have a := at_same h e g
    have := Ends.page (m := t.tables) (x := x) l T r (by rw [a]; exact (good_same e _ _).2 o) (by rw [a]; exact f)
    rwa [a] at this
  | next l T r q r' d o f _ ih =>
    have a := at_same h e g
    exact .next l T r q r' d (by rw [a]; exact (good_same e _ _).2 o) (by rw [a]; exact f) (by rw [a]; exact ih (.down l T r g o f))
theorem known_same (h : Shut s n phys tlo thi free) (e : Alike s t tlo thi) {c : List ptc_entry} (k : Known s.tables c) : Known t.tables c := by
  intro y hy lv
  obtain ⟨a1, a2, a3, a4⟩ := k y hy lv
  refine ⟨a1, a2, a3, fun x hx => ?_⟩
  obtain ⟨T, g, b, o⟩ := a4 x hx
  exact ⟨T, reach_same h e g, by rw [at_same h e g]; exact b, (good_same e _ _).2 o⟩
theorem leads_same (h : Shut s n phys tlo thi free) (e : Alike s t tlo thi) (c0 : t.regs .CR0 = s.regs .CR0) (cp : t.regs .cur_cpl = s.regs .cur_cpl) {a : PTAccess} {x q : BitVec 64} (g : Leads s.tables s a x q) : Leads t.tables t a x q := by
  obtain ⟨r, d, k, al, w⟩ := g
  refine ⟨r, d, by rw [e.first]; exact ends_same h e k .top, ?_, w⟩
  rw [← al]; cases a <;> simp [allowed, c0, cp]
/-! ## The same in Level.lean -/
def spots (l : Level.State U) (a : Nat) (L : List UInt8) (k : Nat) : List (Option Nat × UInt8) := (L.zipIdx k).map fun (b, i) => ((Level.translate l.mem l.rights.cr3 (a + i)).map (·.place), b)
theorem spots_up (l : Level.State U) (a : Nat) : ∀ (L : List UInt8) (k : Nat), spots l a L (k + 8) = spots l (a + 8) L k
  | [], _ => rfl
  | b :: L, k => by
    have := spots_up l a L (k + 1)
    simp only [spots, List.zipIdx_cons, List.map_cons] at this ⊢
    rw [show k + 8 + 1 = k + 1 + 8 by omega, this, show a + (k + 8) = a + 8 + k by omega]
/-- 8 bytes more at the low end -/
theorem write_more (l : Level.State U) (a v Q q : Nat) (L : List UInt8) (h : ∀ i, i < 8 → (Level.translate l.mem l.rights.cr3 (a + i)).map (·.place) = some (Q + i)) :
    (l.write a (Level.bytes v ++ L)).mem q = if Q ≤ q ∧ q < Q + 8 then UInt8.ofNat (v / 256 ^ (q - Q)) else (l.write (a + 8) L).mem q := by
  have e : ∀ (a : Nat) (L : List UInt8), (l.write a L).mem q = ((spots l a L 0).lookup (some q)).getD (l.mem q) := fun _ _ => rfl
  have s : spots l a (Level.bytes v ++ L) 0 = spots l a (Level.bytes v) 0 ++ spots l (a + 8) L 0 := by
    rw [← spots_up]; simp only [spots, List.zipIdx_append, List.map_append]; rfl
  rw [e, e, s, List.lookup_append]
  have b : spots l a (Level.bytes v) 0 = (List.range 8).map fun i => (some (Q + i), UInt8.ofNat (v / 256 ^ i)) := by
    simp only [spots, Level.bytes, List.range, List.range.loop, List.map, List.zipIdx]
    simp only [h 0 (by omega), h (0 + 1) (by omega), h (0 + 1 + 1) (by omega), h (0 + 1 + 1 + 1) (by omega), h (0 + 1 + 1 + 1 + 1) (by omega), h (0 + 1 + 1 + 1 + 1 + 1) (by omega), h (0 + 1 + 1 + 1 + 1 + 1 + 1) (by omega), h (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega)]
  rw [b]; simp only [List.range, List.range.loop, List.map, List.lookup]
  by_cases k : Q ≤ q ∧ q < Q + 8
  · rw [ite_eq_left k]
    have y (i : Nat) : (Q + (i + 1) == Q) = false := by rw [beq_eq_false_iff_ne]; omega
    rcases (by omega : q = Q + 0 ∨ q = Q + 1 ∨ q = Q + 2 ∨ q = Q + 3 ∨ q = Q + 4 ∨ q = Q + 5 ∨ q = Q + 6 ∨ q = Q + 7) with z | z | z | z | z | z | z | z <;> rw [z] <;> simp [y]
  · rw [ite_eq_right k]
    have z (i : Nat) (hi : i < 8) : (q == Q + i) = false := by rw [beq_eq_false_iff_ne]; omega
    have z0 := z 0 (by omega); rw [Nat.add_zero] at z0
    simp [z, z0]
/-- what is not hit stays -/
theorem write_else (l : Level.State U) (a q : Nat) (L : List UInt8) (h : ∀ i p, i < L.length → Level.translate l.mem l.rights.cr3 (a + i) = some p → p.place ≠ q) : (l.write a L).mem q = l.mem q := by
  have e : (l.write a L).mem q = ((spots l a L 0).lookup (some q)).getD (l.mem q) := rfl
  have z : (spots l a L 0).lookup (some q) = none := by
    rw [List.lookup_eq_none_iff]; intro p hp
    simp only [spots, List.mem_map, Prod.exists] at hp
    obtain ⟨b, i, hi, rfl⟩ := hp
    have := List.mem_zipIdx hi
    rw [bne_iff_ne]; intro e
    obtain ⟨p, hp, k⟩ := Option.map_eq_some_iff.1 e.symm
    exact h i p (by omega) hp k
  rw [e, z]; rfl
/-- 8 bytes that ring 0 may write: where they lie, for both -/
theorem goal_of (h : Shut t n phys tlo thi free) (z : t.regs .cur_cpl = 0) {cr3 : Nat} (e3 : cr3 = (t.regs .CR3).toNat) (x : BitVec 64) (al : x.toNat % 8 = 0)
    (w : ∀ i, i < 8 → ((Level.translate n cr3 (x.toNat + i)).any (·.write)) = true) :
    ∃ q, (Leads t.tables t .PT_Write x q) ∧ (q.toNat < 2 ^ 53) ∧ ∀ i, i < 8 → (Level.translate n cr3 (x.toNat + i)).map (·.place) = some (q.toNat + i) := by
  have t0 := w 0 (by omega)
  rw [Nat.add_zero, Option.any_eq_true] at t0
  obtain ⟨g, hg, gw⟩ := t0
  simp only [Level.translate] at hg
  split at hg
  · rename_i k
    have f : t.tables.first.toNat = Level.bits 12 40 cr3 * 4096 := by rw [e3]; exact field _
    rw [← f] at hg
    obtain ⟨q, r, d, e, eq, lt, wd⟩ := walk_ends h.same h.big h.few x 3 (by omega) t.tables.first all_rights _ g (by rw [f]; have := bits_lt 12 40 cr3; omega) (fun _ => by decide) h.closed hg
    obtain ⟨w1, w2⟩ := wd gw
    refine ⟨q, ⟨r, d, e, by simp [allowed, z, w1], fun _ => w2⟩, by omega, fun i hi => ?_⟩
    simp only [Level.translate, canonical_near al hi, k, ite_true]
    rw [← f, walk_near al hi 4 _ _ _ hg]; simp [eq]
  · cases hg
/-- **after some pushes**: the bytes `L` lie below `top`, in the model and in Level.lean; only the cache has changed besides -/
structure Pile (t : St) (l : Level.State U) (top : Nat) (L : List Nat) (u : St) : Prop where
  regs : ∃ c, (Known u.tables c) ∧ (u.regs = (t.set .ptc c).regs)
  mem : Same u.mem (l.write (top - 8 * L.length) (L.flatMap Level.bytes)).mem
/-- the place for the pushes: 48 bytes that ring 0 may write, and not in the page tables -/
structure Room (l : Level.State U) (top tlo thi : Nat) : Prop where
  low : 48 ≤ top
  even : top % 8 = 0
  write : l.writable (top - 48) 48 = true
  apart : ∀ i p, i < 48 → Level.translate l.mem l.rights.cr3 (top - 48 + i) = some p → p.place < tlo ∨ thi ≤ p.place
theorem bytes_len (L : List Nat) : (L.flatMap Level.bytes).length = 8 * L.length := by
  induction L with
  | nil => rfl
  | cons v L ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Level.bytes]; omega
section
variable {l : Level.State U} {top : Nat} {L : List Nat} {u : St}
theorem pile_alike (h : Shut t l.mem phys tlo thi free) (o : Room l top tlo thi) (few : L.length ≤ 6) (hp : Pile t l top L u) :
    (Alike t u tlo thi) ∧ (Shut u (l.write (top - 8 * L.length) (L.flatMap Level.bytes)).mem phys tlo thi free) := by
  obtain ⟨c, kc, er⟩ := hp.regs
  have keep (q : Nat) (h1 : tlo ≤ q) (h2 : q < thi) : (l.write (top - 8 * L.length) (L.flatMap Level.bytes)).mem q = l.mem q := write_else l _ q _ fun i p hi hp' e => by
    rw [bytes_len] at hi; have := o.low
    have := o.apart (48 - 8 * L.length + i) p (by omega) (by rw [show top - 48 + (48 - 8 * L.length + i) = top - 8 * L.length + i by omega]; exact hp')
    omega
  have f : u.tables.first = t.tables.first := by simp [St.tables, er]
  have b : u.regs .has_page1gb = t.regs .has_page1gb := by simp [er]
  refine ⟨⟨f, b, fun q h1 h2 => ?_⟩, ⟨hp.mem, by rw [b]; exact h.big, h.few, by rw [f]; exact Level.closed_same keep _ _ _ h.closed⟩⟩
  apply BitVec.eq_of_toNat_eq
  rw [← hp.mem q, keep _ h1 h2, h.same q]
theorem pile_none (k : Known t.tables (t.regs .ptc)) (h : Same t.mem l.mem) : Pile t l top [] t := ⟨⟨_, k, by rw [St.set_self]⟩, h⟩
theorem push_one (h : Shut t l.mem phys tlo thi free) (e3 : l.rights.cr3 = (t.regs .CR3).toNat) (pl : Plain t) (z : t.regs .cur_cpl = 0) (dr : t.regs .DR7 = 0x400#64) (o : Room l top tlo thi)
    (hp : Pile t l top L u) (few : L.length < 6) (sp v : BitVec 64) (es : sp.toNat = top - 8 * L.length) (Q : BitVec 64 → St → Prop) (E)
    (k : ∀ u', Pile t l top (v.toNat :: L) u' → (BitVec.subInt sp 8).toNat = top - 8 * (v.toNat :: L).length → Q (BitVec.subInt sp 8) u') : Runs (push_to_stack sp v) Q E u := by
  obtain ⟨al, su⟩ := pile_alike h o (by omega) hp
  obtain ⟨c, kc, er⟩ := hp.regs
  have lo := o.low; have ev := o.even
  have sp' : (BitVec.subInt sp 8).toNat = top - 8 * (L.length + 1) := by
    change (sp - BitVec.ofInt 64 8).toNat = _
    have := sp.isLt
    rw [BitVec.toNat_sub, show (BitVec.ofInt 64 8).toNat = 8 from rfl]; omega
  have pu : Plain u := by
    have := pl.ptc c
    constructor <;> rw [er] <;> first | exact this.ept | exact this.a20 | exact this.vmx | exact this.paging | exact this.long | exact this.nx | exact this.four | exact this.pcid | exact this.mode | exact this.free
  have si : Sit u.tables u := ⟨rfl, pu, by rw [show u.regs .ptc = c by rw [er, same]]; exact kc, by rw [er, other _ _ _ (by decide)]; exact dr⟩
  obtain ⟨q, lq, q53, at'⟩ := goal_of h z e3 (BitVec.subInt sp 8) (by rw [sp']; omega) fun i hi => by
    have := o.write
    simp only [Level.State.writable, List.all_eq_true, List.mem_range] at this
    have := this (48 - 8 * (L.length + 1) + i) (by omega)
    rwa [show top - 48 + (48 - 8 * (L.length + 1) + i) = (BitVec.subInt sp 8).toNat + i by rw [sp']; omega] at this
  have lu := leads_same h al (by rw [er, other _ _ _ (by decide)]) (by rw [er, other _ _ _ (by decide)]) lq
  simp only [push_to_stack, bind']
  refine store8 u si v q lu (by rw [sp']; omega) _ _ fun c' kc' => ?_
  have mem : Same ((u.set .ptc c').put q 8 v).mem (l.write (top - 8 * (v.toNat :: L).length) ((v.toNat :: L).flatMap Level.bytes)).mem := fun p => by
    rw [List.flatMap_cons, write_more l _ v.toNat q.toNat p.toNat _ (by rw [List.length_cons, ← sp']; exact at'), List.length_cons, show top - 8 * (L.length + 1) + 8 = top - 8 * L.length by omega]
    have hit : (p - q).toNat < 8 ↔ (q.toNat ≤ p.toNat ∧ p.toNat < q.toNat + 8) := by rw [BitVec.toNat_sub]; omega
    change _ = (if (p - q).toNat < 8 then BitVec.extractLsb' (8 * (p - q).toNat) 8 v else u.mem p).toNat
    by_cases y : (p - q).toNat < 8
    · rw [ite_eq_left y, ite_eq_left (hit.1 y)]
      have : (p - q).toNat = p.toNat - q.toNat := by have := hit.1 y; rw [BitVec.toNat_sub]; omega
      rw [this, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl
    · rw [ite_eq_right y, ite_eq_right (fun z => y (hit.2 z))]; exact hp.mem p
  have rg : ((u.set .ptc c').put q 8 v).regs = (t.set .ptc c').regs := by
    funext r; change (u.set .ptc c').regs r = _
    by_cases e : Register.ptc = r
    · subst e; rw [same, same]
    · rw [other _ _ _ e, other _ _ _ e, er, other _ _ _ e]
  have pile' : Pile t l top (v.toNat :: L) ((u.set .ptc c').put q 8 v) := by
    have first : ((u.set .ptc c').put q 8 v).tables.first = u.tables.first := by simp only [St.tables, rg, er, other _ _ _ (show Register.ptc ≠ .CR3 by decide)]
    have big : ((u.set .ptc c').put q 8 v).tables.big = u.tables.big := by simp only [St.tables, rg, er, other _ _ _ (show Register.ptc ≠ .has_page1gb by decide)]
    refine ⟨⟨c', known_same su ⟨first, big, fun p h1 h2 => ?_⟩ kc', rg⟩, mem⟩
    change (if (p - q).toNat < 8 then _ else u.mem p) = _
    refine ite_eq_right fun y => ?_
    have hit : q.toNat ≤ p.toNat ∧ p.toNat < q.toNat + 8 := by rw [BitVec.toNat_sub] at y; omega
    obtain ⟨g, g1, g2⟩ := Option.map_eq_some_iff.1 (at' (p.toNat - q.toNat) (by omega))
    have := o.apart (48 - 8 * (L.length + 1) + (p.toNat - q.toNat)) g (by omega) (by rw [show top - 48 + (48 - 8 * (L.length + 1) + (p.toNat - q.toNat)) = (BitVec.subInt sp 8).toNat + (p.toNat - q.toNat) by rw [sp']; omega]; exact g1)
    omega
  exact k _ pile' (by rw [sp', List.length_cons])
end
end Runs
