-- SPDX-License-Identifier: GPL-2.0-only
import Early
/-! # What `prep` leaves behind -/
namespace Early
open Code Code.Prep Base Asm
/-- where the things are, all in the firmware's memory. `A`: `prep` itself; `P`: what AllocatePages gave; `S`: the stack; `T`, `B`: the firmware's system table and its boot services; `C`: its first page table; `N`: the length of the image -/
structure Spots where (A P S T B C N : Nat)
namespace Spots
variable (p : Spots)
/-- the window's memory: whole pages of 2 MiB; and the tables behind it -/
def win : Nat := (p.P + 0x1FFFFF) / 0x200000 * 0x200000
def tab : Nat := p.win + 0x20000000
/-- `n` bytes at `a` have nothing in common with the new memory -/
def Away (a n : Nat) : Prop := a + n ≤ p.P ∨ p.P + PAGES * 4096 ≤ a
/-- the firmware's first table lies where cr3 says, and its second one for the first 512 GiB where the first entry says -/
structure Fits (own : Nat → Prop) (m : Mem) (D : Nat) : Prop where
  page : p.P % 4096 = 0
  low : p.P + PAGES * 4096 ≤ 2 ^ 31
  new : can own p.P (PAGES * 4096)
  size : p.N % 8 = 0 ∧ 0 < p.N ∧ p.N ≤ 0x20000000
  mine : 144 ≤ p.A ∧ can own (p.A - 128) (128 + 1024 + p.N) ∧ p.Away (p.A - 128) (128 + 1024 + p.N) ∧ p.A + 1024 + p.N < 2 ^ 64
  says : ld8 m (p.A + LEN) = UInt64.ofNat p.N
  stack : can own (p.S + 64) 8 ∧ p.Away (p.S + 64) 8 ∧ p.S + 72 < 2 ^ 64
  table : p.C % 4096 = 0 ∧ can own p.C 4096 ∧ p.Away p.C 4096 ∧ p.C + 4096 < 2 ^ 52
  first : (ld8 m p.C).toNat % 2 = 1 → D = (ld8 m p.C).toNat / 4096 % 2 ^ 40 * 4096 ∧ can own D 4096 ∧ p.Away D 4096
  boot : can own (p.B + 352) 8 ∧ p.Away (p.B + 352) 8 ∧ p.B + 360 < 2 ^ 64
/-- **the memory after `prep`**, `m` before, `D` as above -/
structure Made (m m' : Mem) (D : Nat) (cr3 : UInt64) : Prop where
  rest : ∀ a, a < p.P ∨ p.P + PAGES * 4096 ≤ a → m' a = m a
  one : ld8 m' p.tab = UInt64.ofNat (p.tab + 0x1003) ∧ ∀ i < 512, i ≠ 0 → ld8 m' (p.tab + 8 * i) = ld8 m (p.C + 8 * i)
  two : ld8 m' (p.tab + 0x1000 + 8 * 2) = UInt64.ofNat (p.tab + 0x2003) ∧ ∀ i < 512, i ≠ 2 → ld8 m' (p.tab + 0x1000 + 8 * i) = ld8 m (D + 8 * i)
  three : (∀ i < 256, ld8 m' (p.tab + 0x2000 + 8 * i) = UInt64.ofNat (p.win + 0x83 + i * 0x200000)) ∧ ∀ i < 256, ld8 m' (p.tab + 0x2800 + 8 * i) = 0
  gate : slice m' (p.tab + 0x3000) THEIRS = slice m (p.A - 128) THEIRS ∧ slice m' (p.tab + 0x3000 + 104) 24 = slice m (p.A - 128 + 104) 24
  words : ld8 m' (p.tab + 0x3000 + THEIRS) = cr3 ∧ ld8 m' (p.tab + 0x3000 + OURS) = UInt64.ofNat p.tab ∧ ld8 m' (p.tab + 0x3000 + STACK) = UInt64.ofNat p.S
  image : slice m' p.win p.N = slice m (p.A + 1024) p.N
end Spots
variable {own : Nat → Prop} {Q : List Ins → Cpu → Prop}
theorem and_page (x : UInt64) : x &&& UInt64.ofNat ADDRESS = UInt64.ofNat (x.toNat / 4096 % 2 ^ 40 * 4096) := by
  apply UInt64.toNat_inj.1; apply Nat.eq_of_testBit_eq; intro i
  rw [UInt64.toNat_and, Nat.testBit_and, show (UInt64.ofNat ADDRESS).toNat = (2 ^ 40 - 1) * 2 ^ 12 from rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), show (4096 : Nat) = 2 ^ 12 from rfl]
  rw [Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and]; rw [show i - 12 + 12 = i by omega, Bool.and_comm]
  · simp [h]
theorem odd_bit (x : UInt64) : (x <<< (UInt64.ofNat 63) = 0) = (x.toNat % 2 = 0) := by
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft]; simp only [UInt64.toNat_ofNat', Nat.shiftLeft_eq]; have := x.toNat_lt
  rw [show (0 : UInt64).toNat = 0 from rfl]; simp only [Nat.reduceMod, Nat.reducePow, eq_iff_iff]; omega
theorem round_up {c : Nat} (h : c < 2 ^ 31) : (UInt64.ofNat c + off 0x1FFFFF) >>> UInt64.ofNat 21 <<< UInt64.ofNat 21 = UInt64.ofNat ((c + 0x1FFFFF) / 0x200000 * 0x200000) := by
  rw [off_nat (by decide), ← UInt64.ofNat_add]; apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]; simp only [UInt64.toNat_ofNat', Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; simp only [Nat.reduceMod, Nat.reducePow]; omega
/-- `STOP: start` is asked for -/
def Says (p : Spots) (m : Mem) (l : List Ins) (c : Cpu) : Prop := (∃ r, l = .jr 14 :: r) ∧ c.mem = m ∧ c.reg 14 = UInt64.ofNat (p.A - STUB) ∧ c.reg 15 = UInt64.ofNat (p.A + HALT) ∧ c.reg 1 = ld8 m (p.T + 64) ∧ c.reg 0 = ld8 m ((ld8 m (p.T + 64)).toNat + 8) ∧ c.reg 2 = UInt64.ofNat (p.A + SAY)
theorem halts {p : Spots} {c : Cpu} (h3 : c.reg 3 = UInt64.ofNat p.A) (h13 : c.reg 13 = UInt64.ofNat p.T) (a : 144 ≤ p.A) (o : can own (p.T + 64) 8) (o' : p.T + 72 < 2 ^ 64) (e : can own ((ld8 c.mem (p.T + 64)).toNat + 8) 8) (e' : (ld8 c.mem (p.T + 64)).toNat + 16 < 2 ^ 64)
    (q : ∀ l c', Says p c.mem l c' → Q l c') : Gets own Q (to 9) c := by
  rw [from9]
  have a1 : c.addr 13 64 = p.T + 64 := addr_at h13 (by decide) (by omega)
  refine .ld (by rw [a1]; exact o) (.op rfl (.ld ?_ (.op rfl (.op rfl (.here (q _ _ ⟨⟨_, rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩))))))
  · rw [a1, addr_at (a := (ld8 c.mem (p.T + 64)).toNat) (by show ld8 c.mem _ = _; simp) (by decide) (by omega)]; exact e
  · show c.reg 3 + off (minus STUB) = _; rw [h3]; exact off_minus (by decide) (by decide) a
  · exact lea_at h3 small.2
  · show ld8 c.mem _ = _; rw [a1]
  · show ld8 c.mem _ = _; rw [a1, addr_at (a := (ld8 c.mem (p.T + 64)).toNat) (by show ld8 c.mem _ = _; simp) (by decide) (by omega)]
  · exact lea_at h3 (by decide)
/-! ## The second piece -/
theorem can.sub {own a n b k} (h : can own a n) (h1 : a ≤ b) (h2 : b + k ≤ a + n) : can own b k := ⟨by have := h.1; omega, fun i hi => by have := h.2 (b - a + i) (by omega); rwa [show a + (b - a + i) = b + i by omega] at this⟩
theorem slice_in (m m' : Mem) (y x n k l : Nat) (h : k + l ≤ n) : slice (write m y (slice m' x n)) (y + k) l = slice m' (x + k) l := by
  unfold slice write; refine List.map_congr_left fun i hi => ?_; rw [List.mem_range] at hi
  rw [if_pos (by simp; omega), show y + k + i - y = k + i by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; simp [Nat.add_assoc]
theorem slice_all (m m' : Mem) (y x n : Nat) : slice (write m y (slice m' x n)) y n = slice m' x n := slice_in m m' y x n 0 n (by omega)
theorem ld_in (m m' : Mem) (y x n i : Nat) (h : 8 * i + 8 ≤ n) : ld8 (write m y (slice m' x n)) (y + 8 * i) = ld8 m' (x + 8 * i) := by unfold ld8; rw [slice_in _ _ _ _ _ _ _ h]
theorem but (m : Mem) (a : Nat) (l : List UInt8) (n : Nat) (h : l.length = n) : But m (write m a l) a n := fun i hi => write_off _ _ _ _ (by omega)
theorem but_slice {m m' : Mem} {a n b l : Nat} (h : But m m' a n) (q : b + l ≤ a ∨ a + n ≤ b) : slice m' b l = slice m b l := slice_congr fun i i1 i2 => h i (by omega)
/-- the registers when `prep` jumps into the gate: the ones that xsetbv wants, and the ones that the base wants -/
structure Ready (p : Spots) (c c' : Cpu) : Prop where
  goes : c'.reg 8 = UInt64.ofNat (p.tab + 0x3000 + FIRST)
  base : c'.reg 15 = UInt64.ofNat START
  add : c'.reg 12 = UInt64.ofNat p.win - UInt64.ofNat START
  gate : c'.reg 14 = UInt64.ofNat (p.tab + 0x3000)
  boot : c'.reg 6 = c.reg 6
  copy : c'.reg 7 = ld8 c.mem (p.B + 352)
  system : c'.reg 13 = c.reg 13
  avx : c'.reg 0 = 7 ∧ c'.reg 1 = 0 ∧ c'.reg 2 = 0
  cr4 : c'.reg 5 = (c.reg 5 &&& 0xFFFFFFFFFFFFFF7F) ||| 0x40000
/-- in the middle: `c` when AllocatePages has answered, `c'` now -/
structure Mid (p : Spots) (c c' : Cpu) : Prop where
  keep : ∀ i, i ∉ [0, 1, 8, 9, 10, 11, 12, 14] → c'.reg i = c.reg i
  win : c'.reg 12 = UInt64.ofNat p.win
  tab : c'.reg 14 = UInt64.ofNat p.tab
theorem lie (p : Spots) (h : p.P % 4096 = 0) : p.P ≤ p.win ∧ p.win ≤ p.P + 0x1FF000 ∧ p.win % 0x200000 = 0 ∧ p.tab = p.win + 0x20000000 := ⟨by unfold Spots.win; omega, by unfold Spots.win; omega, by unfold Spots.win; omega, rfl⟩
attribute [irreducible] Spots.win Spots.tab
/-- the firmware's first entry is there, and its memory is not encrypted -/
def Plain (e : UInt64) : Prop := e.toNat % 2 = 1 ∧ e &&& UInt64.ofNat HIGH = 0
def third : List Ins := [.lea 0 14 0x1003, .st 14 0 0, .lea 0 14 0x2003, .st 14 0x1010 0, .lea 0 12 0x83, .num 1 0x200000, .lea 10 14 0x2800, .lab 4] ++ to 4
/-- the two tables of the firmware are copied -/
theorem copied {p : Spots} {D : Nat} {c : Cpu} (F : p.Fits own c.mem D) (h4 : c.reg 4 = UInt64.ofNat p.S) (h7 : (c.reg 7).toNat / 4096 % 2 ^ 40 * 4096 = p.C)
    (got : c.reg 0 = 0 → ld8 c.mem (p.S + 64) = UInt64.ofNat p.P)
    (stop : ∀ c', c'.reg 3 = c.reg 3 → c'.reg 13 = c.reg 13 → (∀ a, a < p.P ∨ p.P + PAGES * 4096 ≤ a → c'.mem a = c.mem a) → Gets own Q (to 9) c')
    (k : ∀ c', c.reg 0 = 0 → Plain (ld8 c.mem p.C) → Mid p c c' → c'.reg 9 = UInt64.ofNat (p.tab + 0x2000) → But c.mem c'.mem p.tab 0x2000 → (∀ i < 512, ld8 c'.mem (p.tab + 8 * i) = ld8 c.mem (p.C + 8 * i)) → (∀ i < 512, ld8 c'.mem (p.tab + 0x1000 + 8 * i) = ld8 c.mem (D + 8 * i)) → Gets own Q third c') : Gets own Q second c := by
  obtain ⟨page, low, new, ⟨n1, n2, n3⟩, ⟨a1, a2, a3, a4⟩, says, ⟨s1, s2, s3⟩, ⟨t1, t2, t3, t4⟩, first, ⟨b1, b2, b3⟩⟩ := F
  have eP : PAGES = 131587 := rfl
  simp only [Spots.Away, eP, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at low new a3 s2 t3 t4 first b2 stop a4 s3 b3 n3
  obtain ⟨w1, w3, _, w2⟩ := lie p page
  refine .op rfl (.jcc rfl (fun _ => stop _ rfl rfl fun _ _ => rfl) fun h0 => ?_)
  have z0 : c.reg 0 = 0 := by simpa [holds, off, unequal] using h0
  have aS : c.addr 4 64 = p.S + 64 := addr_at h4 (by decide) (by omega)
  refine .ld (by change can own (c.addr 4 64) 8; rw [aS]; exact s1) ?_
  iterate 11 refine .op rfl ?_
  have r12 : (ld8 c.mem (c.addr 4 64) + off 0x1FFFFF) >>> UInt64.ofNat 21 <<< UInt64.ofNat 21 = UInt64.ofNat p.win := by rw [aS, got z0, round_up (by omega)]; unfold Spots.win; rfl
  have r14 : UInt64.ofNat 0x20000000 + UInt64.ofNat p.win = UInt64.ofNat p.tab := by rw [← UInt64.ofNat_add, w2, Nat.add_comm]
  -- the first table
  refine copies from2 511 (x := p.C) (y := p.tab) ?_ ?_ ?_ t2 (new.sub (by omega) (by omega)) (by omega) (by omega) (by omega) ?_
  · show c.reg 7 &&& UInt64.ofNat ADDRESS = _; rw [and_page, h7]
  · show UInt64.ofNat 0x20000000 + _ = _; exact (congrArg _ r12).trans r14
  · show UInt64.ofNat 0x20000000 + _ + off 0x1000 = _; rw [show ∀ x, off x = off x from fun _ => rfl, off_nat (n := 0x1000) (by decide)]; exact ((congrArg (· + UInt64.ofNat 0x1000) ((congrArg _ r12).trans r14))).trans (UInt64.ofNat_add ..).symm
  intro c2 k2 m2 _ e9
  replace m2 : c2.mem = write c.mem p.tab (slice c.mem p.C 4096) := m2
  have q : ∀ i, i ∉ [0, 8, 9, 10, 11, 12, 14] → c2.reg i = c.reg i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [k2 i (by simp; omega)]; simp [Cpu.set, hi]
  have g12 : c2.reg 12 = UInt64.ofNat p.win := (k2 12 (by decide)).trans r12
  have g14 : c2.reg 14 = UInt64.ofNat p.tab := (k2 14 (by decide)).trans ((congrArg _ r12).trans r14)
  have g11 : c2.reg 11 = UInt64.ofNat ADDRESS := k2 11 (by decide)
  clear k2
  have B2 : But c.mem c2.mem p.tab 4096 := by rw [m2]; exact but _ _ _ _ (slice_len ..)
  have o1 : ∀ i < 512, ld8 c2.mem (p.tab + 8 * i) = ld8 c.mem (p.C + 8 * i) := fun i hi => by rw [m2, ld_in _ _ _ _ _ _ (by omega)]
  have x0 := o1 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at x0
  have a14 : c2.addr 14 0 = p.tab := addr_at g14 (by decide) (by omega)
  refine .ld (by rw [a14]; exact new.sub (by omega) (by omega)) (.op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => ?_) fun h => (.op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => ?_) fun h' => ?_))))))))
  · exact stop _ (q 3 (by decide)) (q 13 (by decide)) fun a ha => B2 a (by omega)
  · exact stop _ (q 3 (by decide)) (q 13 (by decide)) fun a ha => B2 a (by omega)
  have odd : (ld8 c.mem p.C).toNat % 2 = 1 := by
    have : ¬ (ld8 c2.mem (c2.addr 14 0) <<< UInt64.ofNat 63 = 0) := h
    rw [a14, x0, odd_bit] at this; omega
  have high : ld8 c.mem p.C &&& UInt64.ofNat HIGH = 0 := by
    replace h' : ¬ holds unequal (UInt64.ofNat HIGH &&& ld8 c2.mem (c2.addr 14 0)) (off 0) := h'
    rw [a14, x0, UInt64.and_comm] at h'; simpa [holds, unequal, off] using h'
  obtain ⟨hD, d1, d2⟩ := first odd
  iterate 3 refine .op rfl ?_
  -- the second one
  refine copies from3 511 (x := D) (y := p.tab + 0x1000) ?_ e9 (lea_at g14 (by decide)) d1 (new.sub (by omega) (by omega)) (by omega) (by have := d1.1; omega) (by omega) ?_
  · show ld8 c2.mem (c2.addr 14 0) &&& c2.reg 11 = _; rw [g11, and_page, a14, x0, ← hD]
  intro c3 k3 m3 _ e9'
  replace m3 : c3.mem = write c2.mem (p.tab + 0x1000) (slice c2.mem D 4096) := m3
  replace q : ∀ i, i ∉ [0, 8, 9, 10, 11, 12, 14] → c3.reg i = c.reg i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [k3 i (by simp; omega), ← q i (by simp; omega)]; simp [Cpu.set, hi]
  replace g12 : c3.reg 12 = UInt64.ofNat p.win := (k3 12 (by decide)).trans g12
  replace g14 : c3.reg 14 = UInt64.ofNat p.tab := (k3 14 (by decide)).trans g14
  clear k3
  have B3 : But c2.mem c3.mem (p.tab + 0x1000) 4096 := by rw [m3]; exact but _ _ _ _ (slice_len ..)
  have o2 : ∀ i < 512, ld8 c3.mem (p.tab + 0x1000 + 8 * i) = ld8 c.mem (D + 8 * i) := fun i hi => by rw [m3, ld_in _ _ _ _ _ _ (by omega), ld_but B2 (by omega)]
  refine k c3 z0 ⟨odd, high⟩ ⟨fun i hi => q i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at *; omega), g12, g14⟩ (e9'.trans (by congr 1)) (fun i hi => by rw [B3 i (by omega), B2 i (by omega)]) (fun i hi => by rw [ld_but B3 (by omega), o1 i hi]) o2
def sixth : List Ins := [.lea 8 3 (minus GATE), .lea 10 14 (0x3000 + GATE), .lab 6] ++ to 6
set_option maxHeartbeats 1000000 in
/-- the window's own table, and the two entries that lead to it -/
theorem entries {p : Spots} {c c3 : Cpu} (page : p.P % 4096 = 0) (low : p.P + PAGES * 4096 ≤ 2 ^ 31) (new : can own p.P (PAGES * 4096)) (M : Mid p c c3) (e9' : c3.reg 9 = UInt64.ofNat (p.tab + 0x2000))
    (k : ∀ c', Mid p c c' → c'.reg 9 = UInt64.ofNat (p.tab + 0x3000) → But c3.mem c'.mem p.tab 0x3000 → ld8 c'.mem p.tab = UInt64.ofNat (p.tab + 0x1003) → ld8 c'.mem (p.tab + 0x1010) = UInt64.ofNat (p.tab + 0x2003) →
      (∀ b, p.tab + 8 ≤ b → b + 8 ≤ p.tab + 0x1010 ∨ p.tab + 0x1018 ≤ b → b + 8 ≤ p.tab + 0x2000 → ld8 c'.mem b = ld8 c3.mem b) →
      (∀ i < 256, ld8 c'.mem (p.tab + 0x2000 + 8 * i) = UInt64.ofNat (p.win + 0x83 + i * 0x200000)) → (∀ i < 256, ld8 c'.mem (p.tab + 0x2800 + 8 * i) = 0) → Gets own Q sixth c') : Gets own Q third c3 := by
  obtain ⟨w1, w3, _, w2⟩ := lie p page; obtain ⟨q, g12, g14⟩ := M
  have eP : PAGES = 131587 := rfl
  simp only [eP, Nat.reduceMul, Nat.reducePow] at low new
  have e14 : UInt64.ofNat p.tab + off 0x1003 = UInt64.ofNat (p.tab + 0x1003) := by rw [off_nat (by decide), UInt64.ofNat_add]
  have e14' : UInt64.ofNat p.tab + off 0x2003 = UInt64.ofNat (p.tab + 0x2003) := by rw [off_nat (by decide), UInt64.ofNat_add]
  have a0 : c3.addr 14 0 = p.tab := addr_at g14 (by decide) (by omega)
  have a1010 : c3.addr 14 0x1010 = p.tab + 0x1010 := addr_at g14 (by decide) (by omega)
  unfold third
  refine .op rfl (.st (by change can own (c3.addr 14 0) 8; rw [a0]; exact new.sub (by omega) (by omega)) (.op rfl (.st (by change can own (c3.addr 14 0x1010) 8; rw [a1010]; exact new.sub (by omega) (by omega)) ?_)))
  iterate 4 refine .op rfl ?_
  refine fills4 from4 0x200000 255 (z := p.win + 0x83) (y := p.tab + 0x2000) (lea_at g12 (by decide)) rfl e9' (lea_at g14 (by decide)) (new.sub (by omega) (by omega)) (by omega) ?_
  intro c5 k5 B5 o3 e9
  change But (write (write c3.mem (c3.addr 14 0) (word (c3.reg 14 + off 0x1003))) (c3.addr 14 0x1010) (word (c3.reg 14 + off 0x2003))) _ _ _ at B5
  rw [a0, a1010, g14, e14, e14'] at B5
  generalize h4 : write (write c3.mem p.tab (word (UInt64.ofNat (p.tab + 0x1003)))) (p.tab + 0x1010) (word (UInt64.ofNat (p.tab + 0x2003))) = m4 at B5
  have v1 : ld8 m4 p.tab = UInt64.ofNat (p.tab + 0x1003) := by rw [← h4, ld_other' _ _ _ _ (by omega), ld_same]
  have v2 : ld8 m4 (p.tab + 0x1010) = UInt64.ofNat (p.tab + 0x2003) := by rw [← h4, ld_same]
  have v3 : ∀ b, p.tab + 8 ≤ b → b + 8 ≤ p.tab + 0x1010 ∨ p.tab + 0x1018 ≤ b → ld8 m4 b = ld8 c3.mem b := fun b h h' => by rw [← h4, ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega)]
  have v4 : But c3.mem m4 p.tab 0x2000 := fun i hi => by rw [← h4, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  replace q : ∀ i, i ∉ [0, 1, 8, 9, 10, 11, 12, 14] → c5.reg i = c.reg i := fun i hi => by
    rw [← q i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [k5 i (by simp; omega)]; simp [Cpu.set, Cpu.put, hi]
  replace g12 : c5.reg 12 = UInt64.ofNat p.win := (k5 12 (by decide)).trans g12
  replace g14 : c5.reg 14 = UInt64.ofNat p.tab := (k5 14 (by decide)).trans g14
  clear k5
  iterate 3 refine .op rfl ?_
  refine fills5 from5 255 (y := p.tab + 0x2800) rfl (e9.trans (by congr 1)) (lea_at g14 (by decide)) (new.sub (by omega) (by omega)) (by omega) ?_
  intro c6 k6 B6 o4 e9'
  replace B6 : But c5.mem c6.mem (p.tab + 0x2800) 2048 := B6
  replace B5 : But m4 c5.mem (p.tab + 0x2000) 2048 := B5
  replace q : ∀ i, i ∉ [0, 1, 8, 9, 10, 11, 12, 14] → c6.reg i = c.reg i := fun i hi => by
    rw [← q i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [k6 i (by simp; omega)]; simp [Cpu.set, hi]
  replace g12 : c6.reg 12 = UInt64.ofNat p.win := (k6 12 (by decide)).trans g12
  replace g14 : c6.reg 14 = UInt64.ofNat p.tab := (k6 14 (by decide)).trans g14
  clear k6
  have x1 : But c3.mem c6.mem p.tab 0x3000 := fun i hi => by rw [B6 i (by omega), B5 i (by omega), v4 i (by omega)]
  have x2 : ld8 c6.mem p.tab = UInt64.ofNat (p.tab + 0x1003) := by rw [ld_but B6 (by omega), ld_but B5 (by omega), v1]
  have x3 : ld8 c6.mem (p.tab + 0x1010) = UInt64.ofNat (p.tab + 0x2003) := by rw [ld_but B6 (by omega), ld_but B5 (by omega), v2]
  have x4 : ∀ i < 256, ld8 c6.mem (p.tab + 0x2000 + 8 * i) = UInt64.ofNat (p.win + 0x83 + i * 0x200000) := fun i hi => by rw [ld_but B6 (by omega), o3 i hi]
  have x5 : c6.reg 9 = UInt64.ofNat (p.tab + 0x3000) := by rw [e9']
  exact k c6 ⟨q, g12, g14⟩ x5 x1 x2 x3 (fun b h h' h'' => by rw [ld_but B6 (by omega), ld_but B5 (by omega), v3 b h h']) x4 o4
/-- the gate with its three numbers, and the image -/
theorem gates {p : Spots} {D : Nat} {c c6 : Cpu} (F : p.Fits own c.mem D) (M : Mid p c c6) (h3 : c.reg 3 = UInt64.ofNat p.A) (h4 : c.reg 4 = UInt64.ofNat p.S) (e9 : c6.reg 9 = UInt64.ofNat (p.tab + 0x3000)) (old : But c.mem c6.mem p.tab 0x3000)
    (k : ∀ c', Mid p c c' → But c6.mem c'.mem p.win (p.tab + 0x4000 - p.win) → (∀ b, p.tab ≤ b → b + 8 ≤ p.tab + 0x3000 → ld8 c'.mem b = ld8 c6.mem b) →
      slice c'.mem (p.tab + 0x3000) THEIRS = slice c.mem (p.A - 128) THEIRS ∧ slice c'.mem (p.tab + 0x3000 + 104) 24 = slice c.mem (p.A - 128 + 104) 24 →
      ld8 c'.mem (p.tab + 0x3000 + THEIRS) = c.reg 7 ∧ ld8 c'.mem (p.tab + 0x3000 + OURS) = UInt64.ofNat p.tab ∧ ld8 c'.mem (p.tab + 0x3000 + STACK) = UInt64.ofNat p.S →
      slice c'.mem p.win p.N = slice c.mem (p.A + 1024) p.N → Gets own Q (last ++ .lab 9 :: to 9) c') : Gets own Q sixth c6 := by
  obtain ⟨page, low, new, ⟨n1, n2, n3⟩, ⟨a1, a2, a3, a4⟩, says, _, _, _, _⟩ := F
  obtain ⟨w1, w3, _, w2⟩ := lie p page; obtain ⟨q, g12, g14⟩ := M
  have k' := fun c' a1 a2 a3 => k c' ⟨a1, a2, a3⟩
  clear k; generalize p.tab = tab at *; generalize p.win = win at *
  have eP : PAGES = 131587 := rfl
  simp only [Spots.Away, eP, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd] at low new a3 a2 a4 n3
  have q3 := (q 3 (by decide)).trans h3
  unfold sixth; iterate 3 refine .op rfl ?_
  refine copies from6 15 (x := p.A - 128) (y := tab + 0x3000) ?_ e9 (lea_at g14 (by decide)) (a2.sub (by omega) (by omega)) (new.sub (by omega) (by omega)) (by omega) (by omega) (by omega) ?_
  · show c6.reg 3 + off (minus GATE) = _; rw [q3]; exact off_minus (by decide) (by decide) (by simp only [GATE]; omega)
  intro c7 k7 m7 _ _
  replace m7 : c7.mem = write c6.mem (tab + 0x3000) (slice c6.mem (p.A - 128) 128) := m7
  have B7 : But c6.mem c7.mem (tab + 0x3000) 128 := by rw [m7]; exact but _ _ _ _ (slice_len ..)
  have o7 : ∀ j l, j + l ≤ 128 → slice c7.mem (tab + 0x3000 + j) l = slice c.mem (p.A - 128 + j) l := fun j l h => by rw [m7, slice_in _ _ _ _ _ _ _ h, but_slice old (by omega)]
  replace q : ∀ i, i ∉ [0, 1, 8, 9, 10, 11, 12, 14] → c7.reg i = c.reg i := fun i hi => by
    rw [← q i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [k7 i (by simp; omega)]; simp [Cpu.set, hi]
  replace g12 : c7.reg 12 = UInt64.ofNat win := (k7 12 (by decide)).trans g12
  replace g14 : c7.reg 14 = UInt64.ofNat tab := (k7 14 (by decide)).trans g14
  clear k7
  have q3 := (q 3 (by decide)).trans h3; have q4 := (q 4 (by decide)).trans h4; have q7 := q 7 (by decide)
  have t1 : c7.addr 14 (0x3000 + THEIRS) = tab + 0x3000 + 80 := addr_at g14 (by decide) (by simp only [THEIRS]; omega)
  have t2 : c7.addr 14 (0x3000 + OURS) = tab + 0x3000 + 88 := addr_at g14 (by decide) (by simp only [OURS]; omega)
  have t3 : c7.addr 14 (0x3000 + STACK) = tab + 0x3000 + 96 := addr_at g14 (by decide) (by simp only [STACK]; omega)
  have tL : c7.addr 3 LEN = p.A + LEN := addr_at q3 (by decide) (by simp only [LEN]; omega)
  refine .st (by rw [t1]; exact new.sub (by omega) (by omega)) (.st (by change can own (c7.addr 14 (0x3000 + OURS)) 8; rw [t2]; exact new.sub (by omega) (by omega)) (.st (by change can own (c7.addr 14 (0x3000 + STACK)) 8; rw [t3]; exact new.sub (by omega) (by omega)) (.op rfl (.op rfl ?_))))
  have q6 : ∀ x y : Nat, x = y → UInt64.ofNat x = UInt64.ofNat y := fun _ _ h => by rw [h]
  generalize h8 : write (write (write c7.mem (tab + 0x3000 + 80) (word (c.reg 7))) (tab + 0x3000 + 88) (word (UInt64.ofNat tab))) (tab + 0x3000 + 96) (word (UInt64.ofNat p.S)) = m8
  have B8 : But c7.mem m8 (tab + 0x3000 + 80) 24 := fun i hi => by rw [← h8, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  have y1 : ld8 m8 (tab + 0x3000 + 80) = c.reg 7 := by rw [← h8, ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same]
  have y2 : ld8 m8 (tab + 0x3000 + 88) = UInt64.ofNat tab := by rw [← h8, ld_other' _ _ _ _ (by omega), ld_same]
  have y3 : ld8 m8 (tab + 0x3000 + 96) = UInt64.ofNat p.S := by rw [← h8, ld_same]
  have m8' : ((c7.put (c7.addr 14 (0x3000 + THEIRS)) (word (c7.reg 7))).put (c7.addr 14 (0x3000 + OURS)) (word (c7.reg 14))).put (c7.addr 14 (0x3000 + STACK)) (word (c7.reg 4)) = { c7 with mem := m8, cmp := none } := by
    rw [← h8, t1, t2, t3, q4, q7, g14]; rfl
  change Gets own Q _ (((((c7.put (c7.addr 14 (0x3000 + THEIRS)) (word (c7.reg 7))).put (c7.addr 14 (0x3000 + OURS)) (word (c7.reg 14))).put (c7.addr 14 (0x3000 + STACK)) (word (c7.reg 4))).set 8 (c7.reg 3 + off PREP)).set 9 (c7.reg 12))
  rw [m8']
  have old' : ∀ a l, a + l ≤ p.P ∨ p.P + 538980352 ≤ a → slice m8 a l = slice c.mem a l := fun a l h => by rw [but_slice B8 (by omega), but_slice B7 (by omega), but_slice old (by omega)]
  have len : ld8 m8 (p.A + LEN) = UInt64.ofNat p.N := by rw [← says]; unfold ld8; rw [old' _ _ (by simp only [LEN]; omega)]
  refine .ld (by change can own (c7.addr 3 LEN) 8; rw [tL]; exact a2.sub (by simp only [LEN]; omega) (by simp only [LEN]; omega)) (.op rfl (.op rfl ?_))
  refine copies from7 (p.N / 8 - 1) (x := p.A + 1024) (y := win) ?_ g12 ?_ (a2.sub (by omega) (by omega)) (new.sub (by omega) (by omega)) (by omega) (by omega) (by omega) ?_
  · show c7.reg 3 + off PREP = _; exact lea_at q3 (by decide)
  · show ld8 m8 (c7.addr 3 LEN) + c7.reg 12 = _; rw [tL, len, g12, ← UInt64.ofNat_add]; exact q6 _ _ (by omega)
  intro c9 k9 m9 _ _
  have eN : 8 * (p.N / 8 - 1 + 1) = p.N := by omega
  replace m9 : c9.mem = write m8 win (slice m8 (p.A + 1024) p.N) := by rw [m9, eN]; rfl
  have B9 : But m8 c9.mem win p.N := by rw [m9]; exact but _ _ _ _ (slice_len ..)
  replace q : ∀ i, i ∉ [0, 1, 8, 9, 10, 11, 12, 14] → c9.reg i = c.reg i := fun i hi => by
    rw [← q i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; rw [k9 i (by simp; omega)]; simp [Cpu.set, hi]
  replace g12 : c9.reg 12 = UInt64.ofNat win := (k9 12 (by decide)).trans g12
  replace g14 : c9.reg 14 = UInt64.ofNat tab := (k9 14 (by decide)).trans g14
  clear k9
  have eT : THEIRS = 80 := rfl
  have eO : OURS = 88 := rfl
  have eS : STACK = 96 := rfl
  rw [eT, eO, eS] at k'
  refine k' c9 q g12 g14 (fun i hi => by rw [B9 i (by omega), B8 i (by omega), B7 i (by omega)]) (fun b h h' => by rw [ld_but B9 (by omega), ld_but B8 (by omega), ld_but B7 (by omega)]) ⟨?_, ?_⟩
    ⟨by rw [ld_but B9 (by omega), y1], by rw [ld_but B9 (by omega), y2], by rw [ld_but B9 (by omega), y3]⟩ ?_
  · rw [but_slice B9 (by omega), but_slice B8 (by omega)]; have := o7 0 80 (by decide); rw [Nat.add_zero, Nat.add_zero] at this; exact this
  · rw [but_slice B9 (by omega), but_slice B8 (by omega)]; exact o7 104 24 (by decide)
  · rw [m9]; exact (slice_all ..).trans (old' _ _ (by omega))
theorem lasts {p : Spots} {c c9 : Cpu} (M : Mid p c c9) (h6 : c.reg 6 = UInt64.ofNat p.B) (b1 : can own (p.B + 352) 8) (b3 : p.B + 360 < 2 ^ 64) (same : ld8 c9.mem (p.B + 352) = ld8 c.mem (p.B + 352))
    (k : ∀ l c', c'.mem = c9.mem → Ready p c c' → Q (.jr 8 :: l) c') : Gets own Q (last ++ .lab 9 :: to 9) c9 := by
  obtain ⟨q, g12, g14⟩ := M
  have a6 : c9.addr 6 352 = p.B + 352 := addr_at ((q 6 (by decide)).trans h6) (by decide) (by omega)
  have g : c9.reg 14 + off 0x3000 = UInt64.ofNat (p.tab + 0x3000) := lea_at g14 (by decide)
  unfold last; iterate 7 refine .op rfl ?_
  refine .ld (by change can own (c9.addr 6 352) 8; rw [a6]; exact b1) ?_
  iterate 4 refine .op rfl ?_
  refine .here (k _ _ rfl ⟨?_, rfl, ?_, g, q 6 (by decide), ?_, q 13 (by decide), ⟨rfl, rfl, rfl⟩, ?_⟩)
  · show c9.reg 14 + off 0x3000 + off FIRST = _; rw [g, off_nat (by decide), ← UInt64.ofNat_add]
  · show c9.reg 12 - _ = _; rw [g12]; rfl
  · show ld8 c9.mem (c9.addr 6 352) = _; rw [a6, same]
  · show (c9.reg 5 &&& _) ||| _ = _; rw [q 5 (by decide)]; rfl
/-- **the second piece**: from the answer of AllocatePages on, `prep` comes to the jump into the gate, with everything in its place, or says `STOP: start`: the answer was an error, or the firmware's first entry is empty -/
theorem builds {p : Spots} {D : Nat} {c : Cpu} (F : p.Fits own c.mem D) (h3 : c.reg 3 = UInt64.ofNat p.A) (h4 : c.reg 4 = UInt64.ofNat p.S) (h6 : c.reg 6 = UInt64.ofNat p.B) (h7 : (c.reg 7).toNat / 4096 % 2 ^ 40 * 4096 = p.C)
    (got : c.reg 0 = 0 → ld8 c.mem (p.S + 64) = UInt64.ofNat p.P)
    (stop : ∀ c', c'.reg 3 = c.reg 3 → c'.reg 13 = c.reg 13 → (∀ a, a < p.P ∨ p.P + PAGES * 4096 ≤ a → c'.mem a = c.mem a) → Gets own Q (to 9) c')
    (fin : ∀ l c', c.reg 0 = 0 → Plain (ld8 c.mem p.C) → Ready p c c' → p.Made c.mem c'.mem D (c.reg 7) → Q (.jr 8 :: l) c') : Gets own Q second c := by
  obtain ⟨w1, w3, _, w2⟩ := lie p F.page
  have eP : PAGES = 131587 := rfl
  have n3 := F.size.2.2; have b2 := F.boot.2.1; simp only [Spots.Away, eP] at b2
  refine copied F h4 h7 got stop fun c3 z0 odd M3 e9 old3 o1 o2 => ?_
  refine entries F.page F.low F.new M3 e9 fun c6 M6 e9 old6 v1 v2 v3 v4 v5 => ?_
  have old : But c.mem c6.mem p.tab 0x3000 := fun i hi => by rw [old6 i hi, old3 i (by omega)]
  refine gates F M6 h3 h4 e9 old fun c9 M9 old9 u1 u2 u3 u4 => ?_
  have rest : ∀ a, a < p.P ∨ p.P + PAGES * 4096 ≤ a → c9.mem a = c.mem a := fun a h => by simp only [eP] at h; rw [old9 a (by omega), old a (by omega)]
  refine lasts M9 h6 F.boot.1 F.boot.2.2 (ld_congr fun i i1 i2 => rest i (by simp only [eP]; omega)) fun l c' m R => fin l c' z0 odd R ?_
  rw [m]; refine ⟨rest, ⟨?_, fun i hi h => ?_⟩, ⟨?_, fun i hi h => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_⟩, u2, u3, u4⟩
  · rw [u1 _ (by omega) (by omega), v1]
  · rw [u1 _ (by omega) (by omega), v3 _ (by omega) (by omega) (by omega), o1 i hi]
  · rw [u1 _ (by omega) (by omega)]; exact v2
  · rw [u1 _ (by omega) (by omega), v3 _ (by omega) (by omega) (by omega), o2 i hi]
  · rw [u1 _ (by omega) (by omega), v4 i hi]
  · rw [u1 _ (by omega) (by omega), v5 i hi]
/-! ## The first piece -/
theorem masked {m x : UInt64} (h : ¬ holds unequal (m &&& x) (off 0)) : x &&& m = 0 := by rw [UInt64.and_comm]; simpa [holds, unequal, off] using h
theorem equals {x y : UInt64} (h : ¬ holds unequal x y) : x = y := by simpa [holds, unequal] using h
/-- AllocatePages is asked for: `PAGES` pages of LoaderCode, the last byte below 2^31, the place wanted in the word at 64 of the stack. And the processor has XSAVE and AVX, four levels of tables, no PCID -/
structure Asked (p : Spots) (c c' : Cpu) : Prop where
  mem : c'.mem = write c.mem (p.S + 64) (word (UInt64.ofNat 0x7FFFFFFF))
  goes : c'.reg 14 = UInt64.ofNat (p.A - STUB) ∧ c'.reg 15 = UInt64.ofNat (p.A + BACK)
  call : c'.reg 0 = ld8 c.mem (p.B + 40) ∧ c'.reg 1 = 1 ∧ c'.reg 2 = 1 ∧ c'.reg 8 = UInt64.ofNat PAGES ∧ c'.reg 9 = UInt64.ofNat (p.S + 64)
  boot : c'.reg 6 = UInt64.ofNat p.B
  keep : ∀ i ∈ [3, 4, 5, 7, 13], c'.reg i = c.reg i
  can : c.reg 1 &&& UInt64.ofNat 0x14000000 = UInt64.ofNat 0x14000000 ∧ c.reg 5 &&& UInt64.ofNat 0x821000 = 0 ∧ c.reg 7 &&& UInt64.ofNat HIGH = 0
/-- the three looks at the start, with any three numbers: afterwards two registers have changed, no memory -/
theorem looks {rest : List Ins} (x y z : Nat) {c : Cpu} (stop : ∀ c', c'.reg 3 = c.reg 3 → c'.reg 13 = c.reg 13 → c'.mem = c.mem → Gets own Q (to 9) c')
    (k : ∀ c1, c1.mem = c.mem → (∀ i, i ≠ 0 → i ≠ 1 → c1.reg i = c.reg i) → c.reg 1 &&& UInt64.ofNat x = UInt64.ofNat x → c.reg 5 &&& UInt64.ofNat y = 0 → c.reg 7 &&& UInt64.ofNat z = 0 → Gets own Q rest c1) :
    Gets own Q ([.num 0 x, .and 1 0, .cmp 1 0, .jcc unequal 9, .num 0 y, .and 0 5, .cmpi 0 0, .jcc unequal 9, .num 0 z, .and 0 7, .cmpi 0 0, .jcc unequal 9] ++ rest) c := by
  refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => stop _ rfl rfl rfl) fun x1 => ?_)))
  refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => stop _ rfl rfl rfl) fun x2 => ?_)))
  refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => stop _ rfl rfl rfl) fun x3 => ?_)))
  exact k _ rfl (fun i i0 i1 => by simp [Cpu.set, i0, i1]) (equals x1) (masked x2) (masked x3)
theorem asks {p : Spots} {c : Cpu} (h3 : c.reg 3 = UInt64.ofNat p.A) (h4 : c.reg 4 = UInt64.ofNat p.S) (h13 : c.reg 13 = UInt64.ofNat p.T) (a : 144 ≤ p.A) (s : can own (p.S + 64) 8) (s' : p.S + 72 < 2 ^ 64)
    (t : can own (p.T + 96) 8) (t' : p.T + 104 < 2 ^ 64) (t2 : p.T + 104 ≤ p.S + 64 ∨ p.S + 72 ≤ p.T + 96) (e : ld8 c.mem (p.T + 96) = UInt64.ofNat p.B) (b : can own (p.B + 40) 8) (b' : p.B + 48 < 2 ^ 64) (b2 : p.B + 48 ≤ p.S + 64 ∨ p.S + 72 ≤ p.B + 40)
    (stop : ∀ c', c'.reg 3 = c.reg 3 → c'.reg 13 = c.reg 13 → c'.mem = c.mem → Gets own Q (to 9) c')
    (fin : ∀ l c', Asked p c c' → Q (.jr 14 :: l) c') : Gets own Q (prep1 BACK ++ second) c := by
  have mT : ld8 (write c.mem (p.S + 64) (word (UInt64.ofNat 0x7FFFFFFF))) (p.T + 96) = UInt64.ofNat p.B := by rw [ld_other' _ _ _ _ (by omega), e]
  have mB : ld8 (write c.mem (p.S + 64) (word (UInt64.ofNat 0x7FFFFFFF))) (p.B + 40) = ld8 c.mem (p.B + 40) := ld_other' _ _ _ _ (by omega)
  generalize hw : word (UInt64.ofNat 0x7FFFFFFF) = w at *
  refine looks 0x14000000 0x821000 HIGH (rest := [.num 0 0x7FFFFFFF, .st 4 64 0, .num 1 1, .num 2 1, .num 8 PAGES, .lea 9 4 64, .ld 6 13 96, .ld 0 6 40, .lea 15 3 BACK, .lea 14 3 (minus STUB), .jr 14] ++ second) stop fun c1 m1 q1 f1 f2 f3 => ?_
  have aS' : c1.addr 4 64 = p.S + 64 := addr_at ((q1 4 (by decide) (by decide)).trans h4) (by decide) (by omega)
  refine .op rfl (.st (by change can own (c1.addr 4 64) 8; rw [aS']; exact s) ?_)
  iterate 4 refine .op rfl ?_
  have ex : ∀ c' : Cpu, c'.mem = write c.mem (p.S + 64) w → c'.reg 13 = c.reg 13 → c'.addr 13 96 = p.T + 96 ∧ ld8 c'.mem (c'.addr 13 96) = UInt64.ofNat p.B := fun c' e1 e2 => by
    have : c'.addr 13 96 = p.T + 96 := addr_at (e2.trans h13) (by decide) (by omega)
    exact ⟨this, by rw [this, e1, mT]⟩
  have M : write c1.mem (c1.addr 4 64) (word (UInt64.ofNat 0x7FFFFFFF)) = write c.mem (p.S + 64) w := by rw [aS', hw, m1]
  generalize h5 : (Cpu.set _ 9 _) = c5
  have m5 : c5.mem = write c.mem (p.S + 64) w := by rw [← h5]; exact M
  have q5 : ∀ i ∈ [3, 4, 5, 7, 13], c5.reg i = c.reg i := fun i hi => by rw [← h5]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact q1 _ (by decide) (by decide)
  have r5 : c5.reg 1 = 1 ∧ c5.reg 2 = 1 ∧ c5.reg 8 = UInt64.ofNat PAGES ∧ c5.reg 9 = UInt64.ofNat (p.S + 64) := by rw [← h5]; exact ⟨rfl, rfl, rfl, lea_at ((q1 4 (by decide) (by decide)).trans h4) (by decide)⟩
  clear h5 M
  obtain ⟨y1, y2⟩ := ex c5 m5 (q5 13 (by decide))
  refine .ld (by rw [y1]; exact t) ?_
  rw [y2]; generalize h6 : c5.set 6 (UInt64.ofNat p.B) = c6
  have m6 : c6.mem = write c.mem (p.S + 64) w := by rw [← h6]; exact m5
  have z6 : c6.reg 6 = UInt64.ofNat p.B := by rw [← h6]; rfl
  have q6 : ∀ i, i ≠ 6 → c6.reg i = c5.reg i := fun i hi => by rw [← h6]; simp [Cpu.set, hi]
  clear h6
  have a6 : c6.addr 6 40 = p.B + 40 := addr_at z6 (by decide) (by omega)
  refine .ld (by rw [a6]; exact b) ?_
  rw [a6, m6, mB]
  refine .op rfl (.op rfl ?_)
  generalize h7 : (Cpu.set _ 14 _) = c7
  have m7 : c7.mem = c6.mem := by rw [← h7]; rfl
  have r0 : c7.reg 0 = ld8 c.mem (p.B + 40) := by rw [← h7]; rfl
  have r14 : c7.reg 14 = c6.reg 3 + off (minus STUB) := by rw [← h7]; rfl
  have r15 : c7.reg 15 = c6.reg 3 + off BACK := by rw [← h7]; rfl
  have q7 : ∀ i, i ≠ 0 → i ≠ 6 → i ≠ 14 → i ≠ 15 → c7.reg i = c5.reg i := fun i h0 h6 h1 h2 => by rw [← q6 i h6, ← h7]; simp [Cpu.set, h0, h1, h2]
  have r6 : c7.reg 6 = UInt64.ofNat p.B := by rw [← z6, ← h7]; rfl
  clear h7
  have e3 := (q6 3 (by decide)).trans ((q5 3 (by decide)).trans h3)
  refine .here (fin _ _ ⟨by rw [m7, m6, hw], ⟨?_, by rw [r15]; exact lea_at e3 small.1⟩, ⟨r0, ?_, ?_, ?_, ?_⟩, r6, fun i hi => ?_, ?_, ?_, ?_⟩)
  · rw [r14, e3]; exact off_minus (by decide) (by decide) a
  · rw [q7 1 (by decide) (by decide) (by decide) (by decide)]; exact r5.1
  · rw [q7 2 (by decide) (by decide) (by decide) (by decide)]; exact r5.2.1
  · rw [q7 8 (by decide) (by decide) (by decide) (by decide)]; exact r5.2.2.1
  · rw [q7 9 (by decide) (by decide) (by decide) (by decide)]; exact r5.2.2.2
  · rw [← q5 i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; exact q7 i (by omega) (by omega) (by omega) (by omega)
  · exact f1
  · exact f2
  · exact f3
end Early
