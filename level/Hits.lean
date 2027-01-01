-- SPDX-License-Identifier: GPL-2.0-only
import Line86
import Returns
/-! # A run without an end gets there
`kraken_never` and its like speak of each state up to a point (`Until`), and do not say that the point comes. In a run without an end it does: `hits`, `flow_hits`. And what has gone wrong is counted along the run (`Hist`): `so m i` is what one could see between the steps `m` and `i`. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
section
variable [P : Progs] [B : Boots]
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8}
/-- a run without an end, and its code is `C` -/
structure Endless (C : UInt64 → Option UInt8) (p : Nat → Real) : Prop where
  next : ∀ (k : Nat), Next (p k) (p (k + 1))
  code : ∀ (k : Nat), (p k).cpu.code = C
/-- **it gets there** -/
theorem hits (aw : Away C) {W : Prop} {Q : Real → Prop} {p : Nat → Real} (R : Endless C p) {r : Real} (g : Goes W Q r) : ∀ (i : Nat), p i = r → ∃ (j : Nat), (i ≤ j) ∧ (Q (p j)) := by
  have stuck : ∀ {s s' : X86KState} {a : UInt64}, s.code = C → C a = none → pcOf s = a → x86K.step s = some s' → False := fun hc ha hp e => by
    have := no_step (by rw [hp, hc]; exact ha); rw [this] at e; cases e
  induction g with
  | here q => exact fun i e => ⟨i, Nat.le_refl i, by rw [e]; exact q⟩
  | @instr s s' d e g ih =>
    intro i h; have N := R.next i; have c := R.code i; rw [h] at N c; generalize hr : p (i + 1) = r' at N
    cases N with
    | instr e' => cases e.symm.trans e'; obtain ⟨j, h1, h2⟩ := ih (i + 1) hr; exact ⟨j, by omega, h2⟩
    | gate q _ => exact (stuck c aw.gate q e).elim
    | enter q _ => exact (stuck c aw.boss q e).elim
    | begun q _ => exact (stuck c aw.sixteen q e).elim
  | @gate r q a k ih =>
    intro i h; have N := R.next i; have c := R.code i; rw [h] at N c; generalize hr : p (i + 1) = r' at N
    cases N with
    | instr e' => exact (stuck c aw.gate q e').elim
    | gate _ G => obtain ⟨j, h1, h2⟩ := ih _ G (i + 1) hr; exact ⟨j, by omega, h2⟩
    | enter q' _ => exact (aw.one (q.symm.trans q')).elim
    | begun q' _ => exact (aw.two (q.symm.trans q')).elim
  | @enter s d q a k ih =>
    intro i h; have N := R.next i; have c := R.code i; rw [h] at N c; generalize hr : p (i + 1) = r' at N
    cases N with
    | instr e' => exact (stuck c aw.boss q e').elim
    | gate q' _ => exact (aw.one (q'.symm.trans q)).elim
    | enter _ E => obtain ⟨j, h1, h2⟩ := ih _ E (i + 1) hr; exact ⟨j, by omega, h2⟩
    | begun q' _ => exact (aw.three (q.symm.trans q')).elim
  | @begun s d q k ih =>
    intro i h; have N := R.next i; have c := R.code i; rw [h] at N c; generalize hr : p (i + 1) = r' at N
    cases N with
    | instr e' => exact (stuck c aw.sixteen q e').elim
    | gate q' _ => exact (aw.two (q'.symm.trans q)).elim
    | enter q' _ => exact (aw.three (q'.symm.trans q)).elim
    | begun _ E => obtain ⟨j, h1, h2⟩ := ih _ E (i + 1) hr; exact ⟨j, by omega, h2⟩
/-! What may go wrong outside of us, each with the step `i` of the run at which one sees it -/
/-- at step `i` the base calls the firmware, which is to come back to the label `l` -/
def Call (p : Nat → Real) (i l : Nat) : Prop := (pcOf (p i).cpu = B.gate) ∧ (rg (p i).cpu.core.data 15 = place l)
/-- the firmware has answered the order to read or write a block with an error (the calls of record 14, `Sites`, do not count); or the disk is in the old IDE mode, where nothing is written, because the firmware's driver may not see its errors -/
def Failed (p : Nat → Real) (m e : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (((pcOf (p i).cpu = B.gate) ∧ (¬ Flushing (cpuOf (p i).cpu)) ∧ (∃ (k : Nat), rg (p i).cpu.core.data 0 = B.firm.read k ∨ rg (p i).cpu.core.data 0 = B.firm.write k) ∧ (rg (p (i + 1)).cpu.core.data 0 ≠ 0)) ∨
  ((Call p i 236) ∧ (ld8 (memOf (p (i + 1)).cpu) (Code.V + 12352) = 0x42b526d35e948fe3)))
/-- the firmware does not find disk `d` any more, or finds another one in its place -/
def Gone (p : Nat → Real) (d m e : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (Call p i 267 ∨ Call p i 268) ∧ ¬ ((rg (p (i + 1)).cpu.core.data 0 = 0) ∧ (ld8 (memOf (p (i + 1)).cpu) (Code.V + 12288) = B.firm.this d))
/-- **the firmware has reported the key `k`**: the base has called ReadKeyStroke, and the call has left this letter (`letterOf`, proofs/Disks.lean: two of its four bytes), or 0 if it did not say 0 -/
def Pressed (p : Nat → Real) (m e k : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (Call p i 211) ∧ (letterOf (cpuOf (p (i + 1)).cpu) = k)
/-- the same for record 12, with all 4 bytes (`strokeOf`) -/
def Struck (p : Nat → Real) (m e k : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (Call p i 270) ∧ (strokeOf (cpuOf (p (i + 1)).cpu) = k)
/-- **50 ms of the firmware have passed**: it was told to wait for so long (Stall), and has come back. That they are 50 ms is not said -/
def Rested (p : Nat → Real) (m e : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (pcOf (p i).cpu = B.gate) ∧ (rg (p i).cpu.core.data 0 = B.firm.stall) ∧ (rg (p i).cpu.core.data 1 = 50000)
/-- all five, from step `m` on, before step `i` -/
@[reducible] def so (p : Nat → Real) (m i : Nat) : Hist := ⟨Failed p m i, fun d => Gone p d m i, fun k => Pressed p m i k, fun k => Struck p m i k, Rested p m i⟩
theorem so_le (p : Nat → Real) (m : Nat) {i j : Nat} (h : i ≤ j) : (so p m i).le (so p m j) :=
  ⟨fun ⟨k, a, b, c⟩ => ⟨k, a, by omega, c⟩, fun _ ⟨k, a, b, c⟩ => ⟨k, a, by omega, c⟩, fun _ ⟨k, a, b, c⟩ => ⟨k, a, by omega, c⟩, fun _ ⟨k, a, b, c⟩ => ⟨k, a, by omega, c⟩, fun ⟨k, a, b, c⟩ => ⟨k, a, by omega, c⟩⟩
/-- an answer at step `i` is one of which `Reply` knows what has gone wrong up to it -/
theorem reply_so {p : Nat → Real} {m i : Nat} (hm : m ≤ i) (g : pcOf (p i).cpu = B.gate) (G : Gate (p i) (p (i + 1))) : Reply (Z := so p m (i + 1)) (p i).disks (cpuOf (p i).cpu) (p (i + 1)).disks (cpuOf (p (i + 1)).cpu) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, _, _⟩ := G.reply
  refine Reply.mk (Z := so p m (i + 1)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (fun ns k q _ f n => ?_) (fun l o => ?_) (fun d l _ n => ?_) (fun l => ?_) (fun l => ?_) (fun l q => ?_)
  · exact ⟨i, hm, by omega, .inl ⟨g, ns, ⟨k, f⟩, n⟩⟩
  · exact ⟨i, hm, by omega, .inr ⟨⟨g, l⟩, o.trans (by decide)⟩⟩
  · exact ⟨i, hm, by omega, l.imp (fun l => ⟨g, l⟩) (fun l => ⟨g, l⟩), fun q => n ⟨q.1, q.2⟩⟩
  · exact ⟨i, hm, by omega, ⟨g, l⟩, rfl⟩
  · exact ⟨i, hm, by omega, ⟨g, l⟩, rfl⟩
  · exact ⟨i, hm, by omega, g, l, q⟩
/-- one instruction is one step -/
theorem one_step (aw : Away C) {p : Nat → Real} (R : Endless C p) {i : Nat} {s' : X86KState} (e : x86K.step (p i).cpu = some s') : ((p (i + 1)).cpu = s') ∧ ((p (i + 1)).disks = (p i).disks) ∧ (pcOf (p i).cpu ≠ B.gate) := by
  have N := R.next i; have c := R.code i; generalize hr : p (i + 1) = r' at N ⊢; generalize hs : p i = r at N c e ⊢
  have no : ∀ {a : UInt64}, C a = none → pcOf r.cpu ≠ a := fun ha h => by have := no_step (by rw [h, c]; exact ha); rw [this] at e; cases e
  refine ⟨?_, ?_, no aw.gate⟩
  · cases N with
    | instr e' => cases e.symm.trans e'; rfl
    | gate q _ => exact absurd q (no aw.gate)
    | enter q _ => exact absurd q (no aw.boss)
    | begun q _ => exact absurd q (no aw.sixteen)
  · cases N with
    | instr _ => rfl
    | gate q _ => exact absurd q (no aw.gate)
    | enter q _ => exact absurd q (no aw.boss)
    | begun q _ => exact absurd q (no aw.sixteen)
/-- one instruction, and where it leads -/
theorem goes_on (aw : Away C) {p : Nat → Real} (R : Endless C p) {i : Nat} {d : Disks} {s' : X86KState} (e : x86K.step (p i).cpu = some s') (ed : (p i).disks = d) : ∃ (j : Nat), (i ≤ j) ∧ ((p j).cpu = s') ∧ ((p j).disks = d) := by
  have g : Goes True (fun r => (r.cpu = s') ∧ (r.disks = d)) ⟨(p i).cpu, d⟩ := .instr e (.here ⟨rfl, rfl⟩)
  exact hits aw R g i (by rw [← ed])
theorem gate_next (aw : Away C) {p : Nat → Real} (R : Endless C p) {i : Nat} (g : pcOf (p i).cpu = B.gate) : Gate (p i) (p (i + 1)) := by
  have N := R.next i; have c := R.code i; generalize hr : p (i + 1) = r' at N ⊢; generalize hs : p i = r at N c g ⊢
  cases N with
  | instr e => have := no_step (by rw [g, c]; exact aw.gate); rw [this] at e; cases e
  | gate _ G => exact G
  | enter q _ => exact (aw.one (g.symm.trans q)).elim
  | begun q _ => exact (aw.two (g.symm.trans q)).elim
theorem ring_next (aw : Away C) {p : Nat → Real} (R : Endless C p) {i : Nat} (g : pcOf (p i).cpu = B.boss) : (Enter (p i).cpu (p (i + 1)).cpu) ∧ ((p (i + 1)).disks = (p i).disks) := by
  have N := R.next i; have c := R.code i; generalize hr : p (i + 1) = r' at N ⊢; generalize hs : p i = r at N c g ⊢
  cases N with
  | instr e => have := no_step (by rw [g, c]; exact aw.boss); rw [this] at e; cases e
  | gate q _ => exact (aw.one (q.symm.trans g)).elim
  | enter _ E => exact ⟨E, rfl⟩
  | begun q _ => exact (aw.three (g.symm.trans q)).elim
/-- **the same for `Flow`**: what it says comes, at a later step, with what has gone wrong until then -/
theorem flow_hits (hP : Programs P src comp C) (aw : Away C) {T : [Hist] → Disks → List Ins → Cpu → Prop} {p : Nat → Real} (R : Endless C p) (m : Nat) [Z : Hist] {d : Disks} {l : List Ins} {c : Cpu} (h : Flow T d l c) :
    ∀ (i : Nat), m ≤ i → Z.le (so p m i) → Is (p i).cpu l c → (p i).disks = d → ∃ (j : Nat) (Z' : Hist) (l' : List Ins) (c' : Cpu), (i ≤ j) ∧ (Z'.le (so p m j)) ∧ (T (p j).disks l' c') ∧ (Is (p j).cpu l' c') := by
  induction h with
  | @now Z d l c t => exact fun i hm z I e => ⟨i, Z, l, c, Nat.le_refl i, z, by rw [e]; exact t, I⟩
  | @code U Z d l c L _ ih =>
    intro i hm z I e
    have g : Goes True (fun r => (r.disks = d) ∧ (∃ (l' : List Ins) (c' : Cpu), (U l' c') ∧ (Is r.cpu l' c'))) ⟨(p i).cpu, d⟩ := carry_leads hP L _ d I (R.code i) fun s' l' c' u I' _ => .here ⟨rfl, l', c', u, I'⟩
    obtain ⟨j, h1, h2, l', c', u, I'⟩ := hits aw R g i (by rw [← e])
    obtain ⟨k, Z', l2, c2, a1, a2⟩ := ih l' c' u j (by omega) (z.trans (so_le p m h1)) I' h2
    exact ⟨k, Z', l2, c2, by omega, a2⟩
  | @call Z d l c n g14 g15 pl a _ _ ih =>
    intro i hm z I e; obtain ⟨s', e1, e2, L, g⟩ := to_far I (R.code i) g15 pl
    obtain ⟨j, h1, h2, h3⟩ := goes_on aw R e1 e
    have pg : pcOf (p j).cpu = B.gate := by rw [h2]; exact e2.trans g14
    have G := gate_next aw R pg
    obtain ⟨I', _⟩ := g (p (j + 1)).cpu (by rw [← h2]; exact G.comes)
    have rp := reply_so (m := m) (by omega) pg G; rw [h3, h2] at rp
    have le : Z.le (so p m (j + 1)) := z.trans (so_le p m (by omega))
    obtain ⟨k, Z', l2, c2, a1, a2⟩ := ih (so p m (j + 1)) le _ _ (Like.reply (Z := so p m (j + 1)) L rp) (j + 1) (by omega) (Hist.le_refl _) I' rfl
    exact ⟨k, Z', l2, c2, by omega, a2⟩
  | far lo hi _ ih =>
    intro i hm z I e; obtain ⟨s', e1, e2, I'⟩ := far_st I lo hi
    obtain ⟨j, h1, h2, h3⟩ := goes_on aw R e1 e
    obtain ⟨k, Z', l2, c2, a1, a2⟩ := ih j (by omega) (z.trans (so_le p m h1)) (by rw [h2]; exact I') h3
    exact ⟨k, Z', l2, c2, by omega, a2⟩
  | ring a b g14 g15 pl g1 g2 ha hb _ _ ih =>
    intro i hm z I e; obtain ⟨s', e1, e2, L, g⟩ := to_far I (R.code i) g15 pl
    obtain ⟨j, h1, h2, h3⟩ := goes_on aw R e1 e
    have q : Question a b (cpuOf s') := ⟨(L.reg 1 (by decide)).symm.trans g1, (L.reg 2 (by decide)).symm.trans g2, ha, hb⟩
    obtain ⟨E, d2⟩ := ring_next aw R (i := j) (by rw [h2]; exact e2.trans g14); rw [h2] at E
    obtain ⟨I', _⟩ := g _ E.comes; obtain ⟨m9, w⟩ := E.done a b q
    obtain ⟨k, Z', l2, c2, a1, a2⟩ := ih _ m9 (L.back w) (j + 1) (by omega) (z.trans (so_le p m (by omega))) I' (d2.trans h3)
    exact ⟨k, Z', l2, c2, by omega, a2⟩
end
end Sand.Bytes
