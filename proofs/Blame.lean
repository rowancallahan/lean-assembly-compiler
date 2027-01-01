-- SPDX-License-Identifier: GPL-2.0-only
import March
import Gives
import Sized
/-! # Why the machine stops while a command runs
`tread` names many reasons. While a command runs, only three are left, and all lie outside of our code: the disk has answered with an error, the disk is gone, or a program of nano has too little memory. -/
set_option autoImplicit false
namespace Sand
open Asm Base
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-- the three reasons, the first one only where `sys` reads for itself (`L`); `D`: our disk; `m`: the memory when the machine has stopped: its last order was to run program `k` on `n` bytes, they still lie there, and they were too much for it -/
def Why [Z : Hist] (L : Prop) (D : Nat) (m : Mem) : Prop := ((L) ∧ (Z.sick)) ∨ (Z.gone D) ∨ (∃ (k n : Nat), (k < 6) ∧ (n ≤ 1048576) ∧ (Order m k n) ∧ (P.poor k (slice (view m) 0 n)))
/-- a whole output, cut before a record: that record is one of its records -/
theorem record_at : ∀ (l : List Sys.Rec) (o r : List UInt8), l.flatMap Sys.enc = o ++ r → o.length % 16 = 0 → r ≠ [] → ∃ x ∈ l, r.take 16 = Sys.enc x
  | [], o, r, e, _, n => absurd (List.append_eq_nil_iff.1 e.symm).2 n
  | x :: l, o, r, e, h, n => by
    have lx : (Sys.enc x).length = 16 := Sys.enc_length x
    rw [List.flatMap_cons] at e
    rcases Nat.eq_zero_or_pos o.length with z | z
    · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at e
      exact ⟨x, by simp, by rw [← e, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]⟩
    · have d : l.flatMap Sys.enc = o.drop 16 ++ r := by
        have := congrArg (List.drop 16) e; rwa [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, List.drop_append_of_le_length (by omega)] at this
      obtain ⟨y, m, q⟩ := record_at l _ r d (by rw [List.length_drop]; omega) n
      exact ⟨y, by simp [m], q⟩
theorem nat4_enc {r : List UInt8} {x : Sys.Rec} (e : r.take 16 = Sys.enc x) : (nat4 r 0 = x.2.1.toNat % 4294967296) ∧ (nat4 r 4 = x.2.2.1.toNat % 4294967296) ∧ (nat4 r 8 = x.2.2.2.toNat % 4294967296) ∧ (nat4 r 12 = x.1.toNat % 4294967296) := by
  obtain ⟨a, b, c, d⟩ := Sys.field_enc x.1 x.2.1 x.2.2.1 x.2.2.2
  have f := field_nat r; rw [e] at f
  exact ⟨(f 0 (by decide)).symm.trans b, (f 1 (by decide)).symm.trans c, (f 2 (by decide)).symm.trans d, (f 3 (by decide)).symm.trans a⟩
theorem all_kinds : ∀ (k : Nat), k < 17 → 0 < k → k ≠ 7 → ∃ q ∈ Code.kinds, q.1 = k := by decide
/-- `sys` itself gives something: a whole output, or the record 7 -/
theorem runs_some {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (h : Head s d c t o r p) (l16 : 16 ≤ r.length) (q : nat4 r 12 = 3) (a : nat4 r 0 = 0) : P.sem (nat4 r 0) (slice (view c.mem) 0 (nat4 r 4)) ≠ [] := by
  have z := (h.orders b l16).2.2.1 q a
  have er : r.take 16 = r := List.take_of_length_le (List.drop_eq_nil_iff.1 z)
  have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
  have x : Sys.Exec (o ++ r.take 16) t ⟨view c.mem, d, slice (view c.mem) 0 (nat4 r 4)⟩ :=
    .snoc h.done lc (by rw [field_nat r 3 (by decide), field_nat r 0 (by decide), field_nat r 1 (by decide), field_nat r 2 (by decide), q, a]; exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  rw [er, ← h.whole] at x
  rw [a, P.sys]; rcases sys_long b (.more h.rounds x) with l | ⟨o', l⟩
  · intro e; dsimp only at l; rw [e] at l; simp at l
  · dsimp only at l; rw [l]; unfold Sys.halt; rw [Sys.rcd_eq]; intro e; have := congrArg List.length e; rw [List.length_append, Sys.enc_length] at this; simp at this
variable {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat}
/-- **the stop has one of the three reasons** -/
theorem blame [Z : Hist] {L : Prop} {D : Nat} {m' : Mem} (b : Sys.Start s) (h : Head s d c t o r p) (ne : r ≠ []) (sz : Sys.Takes.Sized L t.next 1 (Sys.m t.next)) (our : (Sys.g t.next 9).toNat = D) (few : D < F.disks) (wh : F.whole D) (low : F.disks ≤ 600) (e : Ends r c.mem m') : Why L D m' := by
  have l16 : 16 ≤ r.length := by have := h.even'; have := List.length_pos_iff.2 ne; omega
  obtain ⟨l, e1, e2, _⟩ := sz
  obtain ⟨x, m, ex⟩ := record_at l o r (e1.symm.trans h.whole) h.even ne
  obtain ⟨a0, a1, a2, a3⟩ := nat4_enc ex
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, z1, z2, z11, z3, zd, z8, z10⟩ := e2 x m
  have k : nat4 r 12 = x.1.toNat := by rw [a3]; omega
  have is : ∀ (v : UInt64), nat4 r 12 = v.toNat → x.1 = v := fun v e => UInt64.toNat_inj.1 (k.symm.trans e)
  have disk : (nat4 r 12 = 4 ∨ nat4 r 12 = 15 ∨ nat4 r 12 = 6 ∨ nat4 r 12 = 14) → nat4 r 0 = D := fun q => by
    rw [a0, zd (by rcases q with q | q | q | q; exact .inl (is 4 q); exact .inr (.inl (is 15 q)); exact .inr (.inr (.inl (is 6 q))); exact .inr (.inr (.inr (is 14 q)))), our]; omega
  have sz' : Code.SIZE = 0x12000000 := rfl
  have ow : Code.OWN = 0x2000000 := rfl
  rcases e with e | e | e | e | e
  · unfold Odd at e; rw [sz', a0, a1, a2] at e
    rcases e with e | ⟨q, e⟩ | ⟨q, e⟩ | ⟨q, e⟩ | ⟨q, e⟩
    · omega
    · exact absurd (z1 (is 1 q)) e
    · have := z2 (is 2 q); omega
    · have := z11 (is 11 q); omega
    · have := z3 (is 3 q); omega
  · obtain ⟨⟨q, e⟩, v, u⟩ := e; rcases e with e | e
    · have := z3 (is 3 q); exact .inr (.inr ⟨nat4 r 0, nat4 r 4, by omega, by omega, u, by rw [v]; exact e⟩)
    · by_cases a : nat4 r 0 = 0
      · exact absurd e (runs_some b h l16 q a)
      · have := (z3 (is 3 q)).1; exact absurd e (gives (by omega) _)
  · unfold Ill at e; rcases e with e | ⟨q, e⟩ | ⟨q, e⟩ | ⟨q, e⟩ | ⟨q, e⟩
    · omega
    · rw [disk q] at e; rcases e with e | e | e
      · omega
      · exact absurd wh e
      · exact .inr (.inl e)
    · exact absurd (is 13 q) k4
    · have := z8 (is 8 q); rw [a0, ow] at e; omega
    · have := z10 (is 10 q); rw [a0] at e; omega
  · exact .inl ⟨k5 (is 4 e.2), e.1⟩
  · obtain ⟨q, hq, e'⟩ := all_kinds (nat4 r 12) (by omega) (by omega) (fun z => k3 (is 7 z)); exact absurd e' (e q hq)
end Sand
