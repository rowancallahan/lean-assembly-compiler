/- Page tables of AArch64 for the same box: the walk for EL0, written from the Arm Architecture Reference Manual, ARM DDI 0487, D8.3 (translation table format, stage 1, granule of 4 KiB, 48 bits of address, TTBR0), and three tables of 4 KiB for the four areas.
   `Places`, `Places.Good`, `Page`, `bit`, `word` and `le8` are those of proofs/boxtables.lean. There is no nano program and no starter for ARM: only this model. Assumed of the registers: the walk through TTBR1 (addresses from 2^48 on) gives EL0 nothing, the bits of the table entries count (TCR_EL1.HPD0 = 0). -/
/-- the walk from a table; `l + 1` levels are left. Bit 0: valid; bit 1: table, or page at the last level; 6: EL0 may read; 7: nobody may write; 10: accessed; 54: EL0 may not execute; in an entry that leads to a table 60: no execution, 61: not for EL0, 62: no writing -/
def walk (mem : Nat → UInt8) : Nat → Nat → Nat → Page → Option Page
  | 0, _, _, _ => none
  | l + 1, t, va, r =>
    let s := 12 + 9 * l; let e := word mem (t + va / 2 ^ s % 512 * 8)
    if !bit 0 e then none
    else if bit 1 e && l != 0 then walk mem l (e % 2 ^ 48 / 4096 * 4096) va ⟨0, r.user && !bit 61 e, r.write && !bit 62 e, r.exec && !bit 60 e⟩
    else if (bit 1 e || l == 1 || l == 2) && (bit 1 e || l != 0) && bit 10 e then some ⟨e % 2 ^ 48 / 2 ^ s * 2 ^ s + va % 2 ^ s, r.user && bit 6 e, r.write && !bit 7 e, r.exec && !bit 54 e⟩
    else none
def translate (mem : Nat → UInt8) (ttbr va : Nat) : Option Page := if va < 2 ^ 48 then walk mem 4 ttbr va ⟨0, true, true, true⟩ else none
def allowed (p : Places) (va : Nat) : Option Page :=
  if 0x80000000 ≤ va ∧ va < 0x80000000 + 2 * MiB then some ⟨p.code + (va - 0x80000000), true, false, true⟩
  else if 0x81000000 ≤ va ∧ va < 0x81000000 + 2 * MiB then some ⟨p.input + (va - 0x81000000), true, false, false⟩
  else if 0x82000000 ≤ va ∧ va < 0x82000000 + 16 * MiB then some ⟨p.output + (va - 0x82000000), true, true, false⟩
  else if 0x88000000 ≤ va ∧ va < 0x88000000 + p.pages * (2 * MiB) then some ⟨p.work + (va - 0x88000000), true, true, false⟩
  else none
/-- entry i of the three tables. A block of 2 MiB for EL0, accessed, not for execution by EL1: 9007199254745025 = 2^53 + 2048 + 1024 + 768 + 64 + 1; 128: read only; 2^54: EL0 may not execute -/
def ent (p : Places) (i : Nat) : Nat :=
  if i < 512 then (if i = 0 then p.tables + 4096 + 3 else 0)
  else if i < 1024 then (if i - 512 = 2 then p.tables + 8192 + 3 else 0)
  else if i - 1024 = 0 then p.code + 9007199254745025 else if i - 1024 = 8 then p.input + 27021597764229057
  else if 16 ≤ i - 1024 ∧ i - 1024 < 24 then p.output + (i - 1024 - 16) * 2097152 + 27021597764228929
  else if 64 ≤ i - 1024 ∧ i - 1024 < 64 + p.pages then p.work + (i - 1024 - 64) * 2097152 + 27021597764228929 else 0
/-- all places below 2^47: the entries hold 48 bits -/
def Room (p : Places) : Prop := p.tables < 2 ^ 47 ∧ p.code < 2 ^ 47 ∧ p.input < 2 ^ 47 ∧ p.output < 2 ^ 47 ∧ p.work < 2 ^ 47
def Loaded (p : Places) (mem : Nat → UInt8) : Prop := ∀ k < 12288, mem (p.tables + k) = .ofNat (ent p (k / 8) / 2 ^ (8 * (k % 8)))
theorem ent_lt (p : Places) (h : Room p) (g : p.Good) (i : Nat) (hi : i < 1536) : ent p i < 2 ^ 64 := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := h; have b5 := g.low.2.2.2.2.2.2
  unfold ent; repeat' split
  all_goals omega
theorem word_eq (p : Places) (h : Room p) (g : p.Good) (mem : Nat → UInt8) (hm : Loaded p mem) (i : Nat) (hi : i < 1536) : word mem (p.tables + i * 8) = ent p i := by
  have e : ∀ j < 8, mem (p.tables + i * 8 + j) = .ofNat (ent p i / 2 ^ (8 * j)) := fun j hj => by
    rw [Nat.add_assoc, hm _ (by omega), show (i * 8 + j) / 8 = i by omega, show (i * 8 + j) % 8 = j by omega]
  have l := ent_lt p h g i hi
  generalize ent p i = a at *
  simp only [word, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons, List.foldr_nil, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide), UInt8.toNat_ofNat', Nat.reduceMul]
  omega
section
variable (mem : Nat → UInt8) (va : Nat)
theorem walk_absent (l t : Nat) (r : Page) (h : word mem (t + va / 2 ^ (12 + 9 * l) % 512 * 8) = 0) : walk mem (l + 1) t va r = none := by
  rw [walk]; dsimp only; rw [h]; rfl
theorem walk_table (l t A : Nat) (hl : l ≠ 0) (r : Page) (h : word mem (t + va / 2 ^ (12 + 9 * l) % 512 * 8) = A + 3) (h1 : A % 4096 = 0) (h2 : A < 2 ^ 48) : walk mem (l + 1) t va r = walk mem l A va ⟨0, r.user, r.write, r.exec⟩ := by
  have b0 : bit 0 (A + 3) = true := by simp [bit]; omega
  have b1 : bit 1 (A + 3) = true := by simp [bit]; omega
  have b60 : bit 60 (A + 3) = false := by simp [bit]; omega
  have b61 : bit 61 (A + 3) = false := by simp [bit]; omega
  have b62 : bit 62 (A + 3) = false := by simp [bit]; omega
  have a : (A + 3) % 2 ^ 48 / 4096 * 4096 = A := by omega
  rw [walk]; dsimp only; rw [h, b0, b1, b60, b61, b62, a]; simp [hl]
/-- a block of 2 MiB: `k` its attributes -/
theorem walk_block (t A k : Nat) (r : Page) (h : word mem (t + va / 2 ^ 21 % 512 * 8) = A + k) (h1 : A % 2 ^ 21 = 0) (h2 : A < 2 ^ 48) (hk : k % 2 ^ 48 < 2 ^ 21) (k0 : k % 4 = 1) (k10 : bit 10 k = true) :
    walk mem 2 t va r = some ⟨A + va % 2 ^ 21, r.user && bit 6 k, r.write && !bit 7 k, r.exec && !bit 54 k⟩ := by
  have b0 : bit 0 (A + k) = true := by simp only [bit, decide_eq_true_eq]; omega
  have b1 : bit 1 (A + k) = false := by simp only [bit, decide_eq_false_iff_not]; omega
  have b6 : bit 6 (A + k) = bit 6 k := by simp only [bit, decide_eq_decide]; omega
  have b7 : bit 7 (A + k) = bit 7 k := by simp only [bit, decide_eq_decide]; omega
  have b10 : bit 10 (A + k) = true := by simp only [bit, decide_eq_true_eq] at *; omega
  have b54 : bit 54 (A + k) = bit 54 k := by simp only [bit, decide_eq_decide]; omega
  have a : (A + k) % 2 ^ 48 / 2 ^ 21 * 2 ^ 21 = A := by omega
  rw [walk]; dsimp only; rw [show 12 + 9 * 1 = 21 from rfl, h, b0, b1, b6, b7, b10, b54, a]; simp
end
/-- **The three tables allow EL0 exactly the four areas with their rights, for every address, and nothing else.** -/
theorem box_tables (p : Places) (h : Room p) (g : p.Good) (mem : Nat → UInt8) (hm : Loaded p mem) (va : Nat) (_ : va < 2 ^ 64) : translate mem p.tables va = allowed p va := by
  have W := word_eq p h g mem hm
  obtain ⟨b0, b1, b2, b3, b4⟩ := h; have b5 := g.low.2.2.2.2.2.2
  obtain ⟨a0, -, a2, a3, a4, a5⟩ := g.aligned
  simp only [Nat.reduceMul] at a2 a3 a4 a5
  have nothing : 2 ^ 32 ≤ va ∨ va / 2 ^ 30 ≠ 2 → allowed p va = none := fun k => by unfold allowed; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  unfold translate
  by_cases can : va < 2 ^ 48
  case neg => rw [if_neg can, nothing (by omega)]
  rw [if_pos can]
  by_cases i4 : va / 2 ^ 39 % 512 = 0
  case neg =>
    rw [nothing (by omega)]; refine walk_absent mem va 3 _ _ ?_
    rw [show 12 + 9 * 3 = 39 from rfl, W _ (by omega), ent, if_pos (by omega), if_neg i4]
  rw [walk_table mem va 3 _ (p.tables + 4096) (by decide) _ (by rw [show 12 + 9 * 3 = 39 from rfl, W _ (by omega), ent, if_pos (by omega), if_pos i4]) (by omega) (by omega)]
  have W3 : word mem (p.tables + 4096 + va / 2 ^ (12 + 9 * 2) % 512 * 8) = ent p (512 + va / 2 ^ 30) := by
    rw [show p.tables + 4096 + va / 2 ^ (12 + 9 * 2) % 512 * 8 = p.tables + (512 + va / 2 ^ 30) * 8 by simp only [Nat.reduceMul, Nat.reduceAdd]; omega, W _ (by omega)]
  by_cases c2 : va / 2 ^ 30 = 2
  case neg => rw [nothing (.inr c2)]; refine walk_absent mem va 2 _ _ ?_; rw [W3, ent, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  rw [walk_table mem va 2 _ (p.tables + 8192) (by decide) _ (by rw [W3, c2, ent, if_neg (by omega), if_pos (by omega), if_pos (by omega)]) (by omega) (by omega)]
  have W2 : word mem (p.tables + 8192 + va / 2 ^ 21 % 512 * 8) = ent p (1024 + (va - 0x80000000) / 2 ^ 21) := by
    rw [show p.tables + 8192 + va / 2 ^ 21 % 512 * 8 = p.tables + (1024 + (va - 0x80000000) / 2 ^ 21) * 8 by omega, W _ (by omega)]
  unfold ent at W2; rw [if_neg (by omega), if_neg (by omega)] at W2
  unfold allowed
  by_cases k0 : (va - 0x80000000) / 2 ^ 21 = 0
  · rw [if_pos (by omega)] at W2
    rw [walk_block mem va _ p.code _ _ W2 (by omega) (by omega) (by decide) (by decide) (by decide), if_pos (by omega)]; simp [bit]; omega
  rw [if_neg (by omega)] at W2; rw [if_neg (by omega)]
  by_cases k1 : (va - 0x80000000) / 2 ^ 21 = 8
  · rw [if_pos (by omega)] at W2
    rw [walk_block mem va _ p.input _ _ W2 (by omega) (by omega) (by decide) (by decide) (by decide), if_pos (by omega)]; simp [bit]; omega
  rw [if_neg (by omega)] at W2; rw [if_neg (by omega)]
  by_cases k2 : 16 ≤ (va - 0x80000000) / 2 ^ 21 ∧ (va - 0x80000000) / 2 ^ 21 < 24
  · rw [if_pos (by omega)] at W2
    rw [walk_block mem va _ _ _ _ W2 (by omega) (by omega) (by decide) (by decide) (by decide), if_pos (by omega)]; simp [bit]; omega
  rw [if_neg (by omega)] at W2; rw [if_neg (by omega)]
  by_cases k3 : 64 ≤ (va - 0x80000000) / 2 ^ 21 ∧ (va - 0x80000000) / 2 ^ 21 < 64 + p.pages
  · rw [if_pos (by omega)] at W2
    rw [walk_block mem va _ _ _ _ W2 (by omega) (by omega) (by decide) (by decide) (by decide), if_pos (by omega)]; simp [bit]; omega
  rw [if_neg (by omega)] at W2
  rw [walk_absent mem va 1 _ _ W2, if_neg (by omega)]
