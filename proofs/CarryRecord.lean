-- SPDX-License-Identifier: GPL-2.0-only
import CarryAsk
/-! # rounds.lean: a record is read, and what each kind does -/
namespace Carry
open Code Base Asm Files
open Fat (le)
variable {E : Env} {data : List UInt8} {op : Nat} {T : List Order → Prop}
/-- the orders until now are the beginning of right ones (`T`) -/
def Fine (T : List Order → Prop) (L : List Order) : Prop := L = [] ∨ ∃ os, T os ∧ L <+: os
/-- **the end**: 0 means that all is done; 1 to 6, that nothing was written; else the orders are the beginning of right ones -/
def Last (E : Env) (T : List Order → Prop) (w : World) : Prop := Ended E w ∧ (w.cpu.reg 8 = 0 → T w.log) ∧ (w.cpu.reg 8 ≠ 0 → (w.cpu.reg 8).toNat ≤ 6 → w.log = []) ∧ Fine T w.log
theorem Last.big {w : World} {L} (e : Ended E w) (r : w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 8 ∨ w.cpu.reg 8 = 9) (l : w.log = L) (g : Fine T L) : Last E T w := by
  refine ⟨e, fun z => ?_, fun _ z => ?_, l ▸ g⟩ <;> rcases r with r | r | r <;> rw [r] at z <;> exact absurd z (by decide)
/-- registers and memory at `record`: the records `b` lie at `p`, the next answer goes to `q` -/
structure Spot' (E : Env) (data : List UInt8) (op : Nat) (c : Cpu) (p : Nat) (b : List UInt8) (q : Nat) : Prop where
  home : Home E data op c.mem
  r3 : c.reg 3 = 2196766720
  r5 : (c.reg 5).toNat = p
  r14 : (c.reg 14).toNat = p + b.length
  r12 : (c.reg 12).toNat = q
  lo : 2181038084 ≤ p
  hi : p + b.length ≤ 2183135232
  here : slice c.mem p b.length = b
  q1 : 2185232384 ≤ q
  q2 : q ≤ 2186280960
theorem le_nat4 (l : List UInt8) (i : Nat) : le l i 4 = nat4 l i := by simp only [le, nat4, show i + 1 + 1 = i + 2 from rfl, show i + 2 + 1 = i + 3 from rfl]; omega
def readCode : List Ins := List.flatten [[.cmp 5 14, .jcc equal Rounds.round, .lea 0 5 16, .cmp 14 0, .jcc below Rounds.broken, .ld 8 5 0, .mov 9 8], Code.low 8, [.shr 9 32, .ld 10 5 8, .mov 11 10], Code.low 10, [.shr 11 32, .mov 5 0]]
def pickCode : List Ins := [.cmpi 11 1, .jcc equal Rounds.read, .cmpi 11 2, .jcc equal Rounds.write, .cmpi 11 3, .jcc equal Rounds.fresh, .cmpi 11 4, .jcc equal Rounds.flush, .cmpi 11 5, .jcc equal Rounds.over, .cmpi 11 6, .jcc equal Rounds.both, .jmp Rounds.broken]
theorem at_record : behind Rounds.record = readCode ++ (pickCode ++ (behind Rounds.record).drop (readCode.length + pickCode.length)) := by decide +kernel
/-- behind the four numbers -/
structure Nums (E : Env) (data : List UInt8) (op : Nat) (c : Cpu) (p : Nat) (b : List UInt8) (q : Nat) : Prop where
  at' : Spot' E data op c (p + 16) (b.drop 16) q
  a : (c.reg 8).toNat = le b 0 4
  n9 : (c.reg 9).toNat = le b 4 4
  n10 : (c.reg 10).toNat = le b 8 4
variable {Good : List Order → Prop} {Q : World → Prop}
theorem record_ok {c p b q o f k} (h : Spot' E data op c p b q) (none' : b = [] → ∀ z, Leads E Good Q ⟨behind Rounds.round, { c with cmp := z }, o, f, k⟩)
    (bad : ∀ w, Ended E w → w.cpu.reg 8 = 7 → w.log = o → w.failed = f → Q w)
    (go : ∀ c', 16 ≤ b.length → c'.mem = c.mem → Nums E data op c' p b q → ∀ n, (n = Rounds.read ∧ le b 12 4 = 1) ∨ (n = Rounds.write ∧ le b 12 4 = 2) ∨ (n = Rounds.fresh ∧ le b 12 4 = 3) ∨ (n = Rounds.flush ∧ le b 12 4 = 4) ∨ (n = Rounds.over ∧ le b 12 4 = 5) ∨ (n = Rounds.both ∧ le b 12 4 = 6) →
      Leads E Good Q ⟨behind n, c', o, f, k⟩) : Leads E Good Q ⟨behind Rounds.record, c, o, f, k⟩ := by
  obtain ⟨H, h3, h5, h14, h12, lo, hi, R, q1, q2⟩ := h
  have p1 : 2181038080 ≤ p := by omega
  have p2 : p ≤ 2197815288 := by omega
  have p3 : 2181038080 ≤ p + 8 := by omega
  have p4 : p + 8 ≤ 2197815288 := by omega
  have p5 : p ≤ 2197815280 := by omega
  have p6 : 2181038072 ≤ p := by omega
  have a8 := add_nat h5 8 (by simp; omega); have a16 := add_nat h5 16 (by simp; omega); simp only [UInt64.reduceToNat] at a8 a16
  have e0 : c.reg 5 = c.reg 14 ↔ b = [] := by rw [← UInt64.toNat_inj, h5, h14, ← List.length_eq_zero_iff]; omega
  rw [at_record]; apply does; unfold readCode; steps [e0, UInt64.lt_iff_toNat_lt, a16, h14, h5, a8, p1, p2, p3, p4, p5, p6]
  refine ⟨fun e => ⟨by decide +kernel, none' e _⟩, fun ne => ⟨fun lt => ⟨by decide +kernel, broken_ok (by exact H) (by simpa using h3) bad⟩, fun ge => ?_⟩⟩
  have ln : 16 ≤ b.length := by omega
  have e1 : slice c.mem p 8 = b.take 8 := by rw [← slice_take _ _ _ _ (show 8 ≤ b.length by omega), R]
  have e2 : slice c.mem (p + 8) 8 = (b.drop 8).take 8 := by rw [← R, slice_drop _ _ _ _ (by omega), slice_take _ _ _ _ (by omega)]
  have h1 := ld_half _ _ _ e1; have h2 := ld_half _ _ _ e2
  have n4 : ∀ (l : List UInt8) i, i + 4 ≤ 8 → nat4 (l.take 8) i = nat4 l i := fun l i h => by unfold nat4; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  have n8 : ∀ (l : List UInt8) i, nat4 (l.drop 8) i = nat4 l (8 + i) := fun l i => by unfold nat4; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  rw [n4 _ _ (by omega), n4 _ _ (by omega)] at h1; rw [n4 _ _ (by omega), n4 _ _ (by omega), n8, n8] at h2
  have G : ∀ c' : Cpu, c'.mem = c.mem → c'.reg 3 = c.reg 3 → c'.reg 5 = c.reg 5 + 16 → c'.reg 14 = c.reg 14 → c'.reg 12 = c.reg 12 → c'.reg 8 = ld8 c.mem p <<< 32 >>> 32 → c'.reg 9 = ld8 c.mem p >>> 32 → c'.reg 10 = ld8 c.mem (p + 8) <<< 32 >>> 32 → Nums E data op c' p b q := by
    intro c' m g3 g5 g14 g12 g8 g9 g10
    refine ⟨⟨by rw [m]; exact H, by rw [g3, h3], by rw [g5, a16], by rw [g14, h14, List.length_drop]; omega, by rw [g12, h12], by omega, by rw [List.length_drop]; omega, ?_, q1, q2⟩, by rw [g8, le_nat4]; exact h1.1, by rw [g9, le_nat4]; exact h1.2, by rw [g10, le_nat4]; exact h2.1⟩
    rw [m, List.length_drop, ← slice_drop _ _ _ _ ln, R]
  generalize hc : (Cpu.mk _ _ _) = c'
  have G' := G c' (by rw [← hc]) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl) (by rw [← hc]; rfl)
  have g11 : (c'.reg 11).toNat = le b 12 4 := by rw [← hc, le_nat4]; exact h2.2
  have m : c'.mem = c.mem := by rw [← hc]
  clear hc G
  have G2 : ∀ z, Nums E data op { c' with cmp := z } p b q := fun z => ⟨⟨G'.at'.home, G'.at'.r3, G'.at'.r5, G'.at'.r14, G'.at'.r12, G'.at'.lo, G'.at'.hi, G'.at'.here, q1, q2⟩, G'.a, G'.n9, G'.n10⟩
  have K := fun z => go { c' with cmp := z } ln m (G2 z)
  have num : ∀ x : UInt64, c'.reg 11 = x → le b 12 4 = x.toNat := fun x e => by rw [← g11, e]
  apply does; unfold pickCode; steps []
  refine ⟨fun e => ⟨by decide +kernel, K _ _ (.inl ⟨rfl, num _ e⟩)⟩, fun _ => ⟨fun e => ⟨by decide +kernel, K _ _ (.inr (.inl ⟨rfl, num _ e⟩))⟩, fun _ => ⟨fun e => ⟨by decide +kernel, K _ _ (.inr (.inr (.inl ⟨rfl, num _ e⟩)))⟩, fun _ => ⟨fun e => ⟨by decide +kernel, K _ _ (.inr (.inr (.inr (.inl ⟨rfl, num _ e⟩))))⟩,
    fun _ => ⟨fun e => ⟨by decide +kernel, K _ _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, num _ e⟩)))))⟩, fun _ => ⟨fun e => ⟨by decide +kernel, K _ _ (.inr (.inr (.inr (.inr (.inr ⟨rfl, num _ e⟩)))))⟩, fun _ => ⟨by decide +kernel, broken_ok (by exact (G2 none).at'.home) (by exact G'.at'.r3) bad⟩⟩⟩⟩⟩⟩⟩
/-! ## 1: read -/
theorem Spot'.same {c c' : Cpu} {p b q} (h : Spot' E data op c p b q) (s : Same c c') (H : Home E data op c'.mem) (m : ∀ i, p ≤ i → i < p + b.length → c'.mem i = c.mem i) : Spot' E data op c' p b q :=
  ⟨H, by rw [s 3 (by decide) (by decide) (by decide) (by decide)]; exact h.r3, by rw [s 5 (by decide) (by decide) (by decide) (by decide)]; exact h.r5, by rw [s 14 (by decide) (by decide) (by decide) (by decide)]; exact h.r14,
    by rw [s 12 (by decide) (by decide) (by decide) (by decide)]; exact h.r12, h.lo, h.hi, by rw [slice_congr m]; exact h.here, h.q1, h.q2⟩
def takeCode : List Ins := [.num 0 (Rounds.INPUT + Rounds.FULL - 512 + 1), .cmp 12 0, .jcc atLeast Rounds.broken, .mov 6 12, .num 2 1, .adr 13 24, .jmp Rounds.ask]
theorem at_read : behind Rounds.read = takeCode ++ (behind Rounds.read).drop takeCode.length := by decide +kernel
theorem at_24 : behind 24 = [.lea 12 12 512, .jmp Rounds.record] ++ (behind 24).drop 2 := by decide +kernel
theorem read_ok {c p b q o k} (h : Nums E data op c p b q) (now : Good o) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w)
    (go : ∀ c', Spot' E data op c' (p + 16) (b.drop 16) (q + 512) → slice c'.mem 2185232384 (q + 512 - 2185232384) = slice c.mem 2185232384 (q - 2185232384) ++ done E.disk o (le b 0 4) → Leads E Good Q ⟨behind Rounds.record, c', o, false, k⟩) : Leads E Good Q ⟨behind Rounds.read, c, o, false, k⟩ := by
  have A := h.at'; have q1 := A.q1; have hi := A.hi
  rw [at_read]; apply does; unfold takeCode; steps [UInt64.le_iff_toNat_le, A.r12]
  refine ⟨fun _ => ⟨by decide +kernel, broken_ok (by exact A.home) (by simpa using A.r3) fun w e r l _ => q' w e (.inl r) l⟩, fun lt => ⟨by decide +kernel, ?_⟩⟩
  refine ask_ok (b := le b 0 4) (a := q) (L := 24) (by exact A.home) (by simpa using A.r3) (by simpa using h.a) (by simpa using A.r12) ⟨by omega, by omega⟩ (by omega) (by simp) (by decide +kernel) (.inl ⟨by simp, fun c' s B R _ => ?_⟩) now q'
  have A' : Spot' E data op c' (p + 16) (b.drop 16) q := ⟨A.home.move fun i hi => B i (by unfold Steady at hi; omega), by rw [s 3 (by decide) (by decide) (by decide) (by decide)]; simpa using A.r3, by rw [s 5 (by decide) (by decide) (by decide) (by decide)]; simpa using A.r5,
    by rw [s 14 (by decide) (by decide) (by decide) (by decide)]; simpa using A.r14, by rw [s 12 (by decide) (by decide) (by decide) (by decide)]; simpa using A.r12, A.lo, A.hi, by rw [slice_congr fun i _ _ => B i (by omega)]; exact A.here, A.q1, A.q2⟩
  rw [at_24]; apply does; steps []
  refine ⟨by decide +kernel, go _ ⟨A'.home, by simpa using A'.r3, by simpa using A'.r5, by simpa using A'.r14, by simpa using add_nat A'.r12 512 (by simp; omega), A.lo, A.hi, A'.here, by omega, by omega⟩ ?_⟩
  simp only
  rw [show q + 512 - 2185232384 = (q - 2185232384) + 512 by omega, slice_append, show 2185232384 + (q - 2185232384) = q by omega, R, slice_congr fun i _ _ => B i (by omega)]
/-! ## 2: write -/
def giveCode : List Ins := [.lea 1 5 512, .cmp 14 1, .jcc below Rounds.broken, .mov 6 5, .mov 5 1, .num 2 2, .adr 13 25, .jmp Rounds.ask]
theorem at_write : behind Rounds.write = giveCode ++ (behind Rounds.write).drop giveCode.length := by decide +kernel
theorem at_25 : behind 25 = [.num 1 1, .st 3 64 1, .jmp Rounds.record] ++ (behind 25).drop 3 := by decide +kernel
/-- behind each write: the mark that something was written -/
theorem mark_ok {c p b q o k} (A : Spot' E data op c p b q) (go : ∀ c', Spot' E data op c' p b q → (∀ i, i < 2196766720 → c'.mem i = c.mem i) → Leads E Good Q ⟨behind Rounds.record, c', o, false, k⟩) : Leads E Good Q ⟨behind 25, c, o, false, k⟩ := by
  have hi := A.hi; have q2 := A.q2
  rw [at_25]; apply does; steps [A.r3]
  refine ⟨by decide +kernel, go _ ⟨A.home.write (.inr (.inr (by rw [word_len]; omega))), by simpa using A.r3, by simpa using A.r5, by simpa using A.r14, by simpa using A.r12, A.lo, A.hi, ?_, A.q1, A.q2⟩ fun i hi => write_off _ _ _ _ (by rw [word_len]; omega)⟩
  simp only; rw [slice_other _ _ _ _ _ (by omega)]; exact A.here
theorem write_ok {c p b q o k} (h : Nums E data op c p b q) (g : 512 ≤ (b.drop 16).length → Good (o ++ [.write (le b 0 4) ((b.drop 16).take 512)])) (now : Good o) (q' : ∀ w, Ended E w → (w.cpu.reg 8 = 7 ∨ w.cpu.reg 8 = 9) → w.log = o → Q w)
    (go : ∀ c', 512 ≤ (b.drop 16).length → Spot' E data op c' (p + 528) ((b.drop 16).drop 512) q → Leads E Good Q ⟨behind Rounds.record, c', o ++ [.write (le b 0 4) ((b.drop 16).take 512)], false, k⟩) : Leads E Good Q ⟨behind Rounds.write, c, o, false, k⟩ := by
  have A := h.at'; have hi := A.hi; have lo := A.lo; have a512 := add_nat A.r5 512 (by simp; omega); simp only [UInt64.reduceToNat] at a512
  rw [at_write]; apply does; unfold giveCode; steps [UInt64.lt_iff_toNat_lt, a512, A.r14]
  refine ⟨fun _ => ⟨by decide +kernel, broken_ok (by exact A.home) (by simpa using A.r3) fun w e r l _ => q' w e (.inl r) l⟩, fun ge => ⟨by decide +kernel, ?_⟩⟩
  have ln : 512 ≤ (b.drop 16).length := by rw [List.length_drop]; omega
  have sl : slice c.mem (p + 16) 512 = (b.drop 16).take 512 := by rw [← slice_take _ _ _ _ ln, A.here]
  refine ask_ok (b := le b 0 4) (a := p + 16) (L := 25) (by exact A.home) (by simpa using A.r3) (by simpa using h.a) (by simpa using A.r5) ⟨by omega, by omega⟩ (by omega) (by simp) (by decide +kernel) (.inr ⟨by simp, by simp only; rw [sl]; exact g ln, fun c' s m _ => ?_⟩) now q'
  simp only at m ⊢; rw [sl]
  refine mark_ok (p := p + 528) (b := (b.drop 16).drop 512) (q := q) ⟨by rw [m]; exact A.home, by rw [s 3 (by decide) (by decide) (by decide) (by decide)]; simpa using A.r3, by rw [s 5 (by decide) (by decide) (by decide) (by decide)]; simpa using a512,
    by rw [s 14 (by decide) (by decide) (by decide) (by decide)]; simp [A.r14]; omega, by rw [s 12 (by decide) (by decide) (by decide) (by decide)]; simpa using A.r12, by omega, by rw [List.length_drop]; omega, ?_, A.q1, A.q2⟩ fun c'' A'' _ => go c'' ln A''
  rw [m, List.length_drop, ← slice_drop _ _ _ _ ln, A.here]
end Carry
