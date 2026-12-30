-- SPDX-License-Identifier: GPL-2.0-only
import Finding
/-! # The start of the base: one device after the other -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop} {Z Z' : Nat → Prop}
def s107 : List Ins := [.ld 1 11 152, .ld 0 11 136, .cmp 1 0, .jcc atLeast 110, .shl 1 3, .num 3 HANDLES, .add 3 1]
def s107b : List Ins := List.flatten [[.ld 1 3 0], Code.real 2 BLOCKS, Code.real 8 (V + 160), [.ld 0 11 (0x1000 + 152), .adr 15 108, .ld 14 11 32, .jr 14]]
def s108 : List Ins := List.flatten [vars, Code.good, [.ld 2 11 160]]
def s109 : List Ins := List.flatten [vars, [.ld 2 11 0x2208]]
def s111 : List Ins := List.flatten [vars, [.ld 1 11 152, .shl 1 5, .num 3 DEV, .add 3 1]]
def s111b : List Ins := List.flatten [[.ld 0 11 160, .st 3 0 0, .ld 0 11 0x2300], Code.low 0, [.st 3 8 0, .ld 0 11 0x2218, .st 3 16 0]]
def s111c : List Ins := List.flatten [[.ld 1 11 152, .shl 1 4, .num 3 (Code.W + 0x1300020), .add 3 1, .ldb 0 11 0x2305, .ld 2 11 0x2308, .shr 2 32, .ld 8 11 0x2310], Code.low 8, [.cmpi 8 4097, .jcc below 112, .num 2 0, .lab 112]]
def s112 : List Ins := [.shl 2 32, .or 0 2, .st 3 0 0, .ld 0 11 0x2318, .st 3 8 0, .ld 1 11 152, .lea 1 1 1, .st 11 152 1, .jmp 107]
theorem at_107 : behind 107 = s107 ++ (s107b ++ ([.lab 108] ++ behind 108)) := by decide +kernel
theorem at_108 : behind 108 = s108 ++ (peekC 109 (V + 0x2200) 32 ++ ([.lab 109] ++ behind 109)) := by decide +kernel
theorem at_109 : behind 109 = s109 ++ (peekC 111 (V + 0x2300) 32 ++ ([.lab 111] ++ behind 111)) := by decide +kernel
theorem at_111 : behind 111 = s111 ++ (s111b ++ (s111c ++ behind 112)) := by decide +kernel
theorem at_112 : behind 112 = s112 ++ (behind 112).drop s112.length := by decide +kernel
/-- a change that leaves the rows alone -/
theorem Rows.but {font i m m'} (h : Rows F P font i m) (e : ∀ x, x < V + 144 ∨ (V + 152 ≤ x ∧ x < V + 160) ∨ (V + 4096 ≤ x ∧ x < V + 4480) ∨ (HANDLES ≤ x ∧ x < DEV + 32 * i) → m' x = m x) (hi : i ≤ F.devs) : Rows F P font i m' := by
  have few := h.few
  have g : ∀ b x, ld8 m b = x → b + 8 ≤ V + 144 ∨ b = V + 152 → ld8 m' b = x := fun b x h q2 => by rw [← h]; exact ld_congr fun i i1 i2 => e i (by nums at *; omega)
  refine ⟨h.know.but 0 0 (by decide) (fun x hx => ⟨hx, by omega⟩) fun x hx _ => e x (by nums at *; omega), g _ _ h.say (by decide), g _ _ h.count (by decide), few, ?_, g _ _ h.next (by decide), fun j hj => ?_, fun j hj => ?_⟩
  · rw [slice_congr fun x h1 h2 => e x (by nums at *; omega)]; exact h.list
  · have q : ∀ k, k ≤ 16 → ld8 m' (DEV + 32 * j + k) = ld8 m (DEV + 32 * j + k) := fun k hk => ld_congr fun x h1 h2 => e x (by nums at *; omega)
    rw [← Nat.add_zero (DEV + 32 * j), q 0 (by omega), Nat.add_zero, q 8 (by omega), q 16 (by omega)]; exact h.dev j hj
  · rw [slice_congr fun x h1 h2 => e x (by simp only [INFO] at *; nums at *; omega)]; exact h.rows j hj
theorem word_two (x y : UInt64) (hx : x.toNat < 4294967296) (hy : y.toNat < 4294967296) : word (x ||| y <<< 32) = Base.le4 x.toNat ++ Base.le4 y.toNat := by
  have e : (x ||| y <<< 32).toNat = x.toNat + 4294967296 * y.toNat := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 32) hx]; omega
  rw [word_bytes _ _ e]; simp only [Base.le4, Path.four, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega
theorem w4_rd (F : Firm) (p : UInt64) (k : Nat) (h : k = 0 ∨ k = 4) : nat4 (F.rd p 8) k = F.w4 (p + UInt64.ofNat k) := by
  rcases h with rfl | rfl <;> simp [Firm.w4, Firm.rd, nat4, List.range_succ, UInt64.add_assoc]
/-- what is known of device `i` goes into its two rows -/
theorem note_device {font i c s t} (K : Rows F P font i c.mem) (hi : i < F.devs) (y : slice c.mem (V + 8960) 32 = F.rd (F.media i) 32) (hb : ld8 c.mem 2200961184 = F.block i) (hr : ld8 c.mem 2200969752 = F.reads i) (hn : ld8 c.mem 2200961176 = UInt64.ofNat i)
    (k : ∀ c', c'.reg 11 = UInt64.ofNat V → Rows F P font (i + 1) c'.mem → Leads F P Good Q ⟨behind 107, c', s, t⟩) : Leads F P Good Q ⟨behind 111, c, s, t⟩ := by
  have few := K.few
  have di : (UInt64.ofNat i).toNat = i := by simp; omega
  have half : ∀ k, k + 8 ≤ 32 → ((ld8 c.mem (V + 8960 + k) <<< 32) >>> 32).toNat = F.w4 (F.media i + UInt64.ofNat k) ∧ (ld8 c.mem (V + 8960 + k) >>> 32).toNat = F.w4 (F.media i + UInt64.ofNat k + 4) := fun k hk => by
    have := ld_half c.mem _ _ (slice_look y k 8 hk); rw [w4_rd _ _ _ (.inl rfl), w4_rd _ _ _ (.inr rfl)] at this; simpa using this
  have i0 := (half 0 (by decide)).1; have i8 := (half 8 (by decide)).2; have i16 := (half 16 (by decide)).1; clear half
  have i24 : ld8 c.mem 2200970008 = F.w8 (F.media i + 24) := ld_look y 24 (by decide)
  have i5 : c.mem 2200969989 = F.byte (F.media i + 5) := by
    have := slice_look y 5 1 (by decide); rw [slice_one] at this; nums at this; simpa [Firm.rd] using this
  nums at i0 i8 i16
  replace i0 : (ld8 c.mem 2200969984 <<< 32 >>> 32).toNat = F.w4 (F.media i) := by rw [i0]; simp
  replace i8 : (ld8 c.mem 2200969992 >>> 32).toNat = F.w4 (F.media i + 12) := by rw [i8, UInt64.add_assoc]; rfl
  replace i16 : (ld8 c.mem 2200970000 <<< 32 >>> 32).toNat = F.w4 (F.media i + 16) := i16
  have hz : ((2201092096 : UInt64) + UInt64.ofNat i <<< 5).toNat = 2201092096 + 32 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, di]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  have hz2 : ((2184183840 : UInt64) + UInt64.ofNat i <<< 4).toNat = 2184183840 + 16 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, di]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  generalize hx : UInt64.ofNat i = x at *
  generalize hid : ld8 c.mem 2200969984 <<< 32 >>> 32 = id at *
  rw [at_111]; apply does; unfold s111; walk [hn]
  generalize (2201092096 : UInt64) + x <<< 5 = z at *
  have z8 := add_nat hz 8 (by simp; omega); have z16 := add_nat hz 16 (by simp; omega); simp only [UInt64.reduceToNat] at z8 z16
  have q1 : ∀ (m : Mem) (v : UInt64), ld8 (write m (2201092096 + 32 * i) (word v)) 2200969984 = ld8 m 2200969984 := fun m v => ld_other' _ _ _ _ (by omega)
  have q2 : ∀ (m : Mem) (v : UInt64), ld8 (write m (2201092096 + 32 * i) (word v)) 2200969752 = ld8 m 2200969752 := fun m v => ld_other' _ _ _ _ (by omega)
  have q3 : ∀ (m : Mem) (v : UInt64), ld8 (write m (2201092096 + 32 * i + 8) (word v)) 2200969752 = ld8 m 2200969752 := fun m v => ld_other' _ _ _ _ (by omega)
  apply does; unfold s111b; walk [hz, z8, z16, hb, hr, hid, q1, q2, q3]
  refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ?_, by omega⟩, by omega⟩, by omega⟩
  generalize hm : write (write (write c.mem (2201092096 + 32 * i) (word (F.block i))) (2201092096 + 32 * i + 8) (word id)) (2201092096 + 32 * i + 16) (word (F.reads i)) = m4
  have o4 : ∀ j, j < 2201092096 + 32 * i ∨ 2201092096 + 32 * i + 24 ≤ j → m4 j = c.mem j := fun j h => by
    rw [← hm, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  have l4 : ∀ b, b + 8 ≤ 2201092096 → ld8 m4 b = ld8 c.mem b := fun b h => ld_congr fun j _ j2 => o4 j (by omega)
  have d4 : ld8 m4 (2201092096 + 32 * i) = F.block i ∧ ld8 m4 (2201092096 + 32 * i + 8) = id ∧ ld8 m4 (2201092096 + 32 * i + 16) = F.reads i := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [← hm]
    · rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same]
    · rw [ld_other' _ _ _ _ (by omega), ld_same]
    · exact ld_same ..
  rw [← l4 _ (by decide)] at hn i24 i8 i16; rw [← o4 _ (by omega)] at i5
  apply does; unfold s111c; walk [hn]
  have few8 : 2184183840 + 16 * i + 16 ≤ 2184247840 := by omega
  have go : ∀ c' : Cpu, c'.mem = m4 → c'.reg 0 = (m4 2200969989).toUInt64 → (c'.reg 2).toNat = F.bytes i → c'.reg 3 = (2184183840 : UInt64) + x <<< 4 → c'.reg 11 = 2200961024 → Leads F P Good Q ⟨behind 112, c', s, t⟩ := by
    intro c' m r0 r2 r3 r11
    generalize (2184183840 : UInt64) + x <<< 4 = z' at *
    have z8' := add_nat hz2 8 (by simp; omega); simp only [UInt64.reduceToNat] at z8'
    have q4 : ∀ v, ld8 (write m4 (2184183840 + 16 * i) (word v)) 2200970008 = ld8 m4 2200970008 := fun v => ld_other' _ _ _ _ (by omega)
    have q5 : ∀ v v', ld8 (write (write m4 (2184183840 + 16 * i) (word v)) (2184183840 + 16 * i + 8) (word v')) 2200961176 = ld8 m4 2200961176 := fun v v' => by rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega)]
    rw [at_112]; apply does; unfold s112; walk [m, r0, r3, r11, hz2, z8', q4, q5, hn, i24]
    refine ⟨fun _ _ => ⟨fun _ _ => ⟨by decide +kernel, k _ (by show c'.reg 11 = _; rw [r11]; decide) ?_⟩, by omega⟩, by omega⟩
    simp only
    generalize hv : (m4 2200969989).toUInt64 ||| c'.reg 2 <<< 32 = v
    generalize hm5 : write (write (write m4 (2184183840 + 16 * i) (word v)) (2184183840 + 16 * i + 8) (word (F.w8 (F.media i + 24)))) 2200961176 (word (x + 1)) = m5
    have o5 : ∀ j, (j < 2184183840 + 16 * i ∨ 2184183840 + 16 * i + 16 ≤ j) → (j < 2200961176 ∨ 2200961184 ≤ j) → m5 j = m4 j := fun j h1 h2 => by
      rw [← hm5, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    have o6 : ∀ j, (j < 2184183840 + 16 * i ∨ 2184183840 + 16 * i + 16 ≤ j) → (j < 2200961176 ∨ 2200961184 ≤ j) → (j < 2201092096 + 32 * i ∨ 2201092096 + 32 * i + 24 ≤ j) → m5 j = c.mem j := fun j h1 h2 h3 => by rw [o5 j h1 h2, o4 j h3]
    have g : ∀ b x, ld8 c.mem b = x → 2184247840 ≤ b ∧ b + 8 ≤ 2200961176 → ld8 m5 b = x := fun b x h q2 => by rw [← h]; exact ld_congr fun j i1 i2 => o6 j (by omega) (by omega) (by omega)
    refine ⟨K.know.but (INFO + 32 + 16 * i) 16 (by simp only [INFO, Base.size]; omega) (fun x hx => by omega) fun j hj h2 => o6 j (by simp only [INFO] at h2; nums at h2; omega) (by nums at hj; omega) (by nums at hj; omega), g _ _ K.say (by decide), g _ _ K.count (by decide), few, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [slice_congr fun j i1 i2 => o6 j (by nums at i1; omega) (by nums at i1; omega) (by nums at i2; omega)]; exact K.list
    · nums; rw [← hm5, ld_same, ← hx, UInt64.ofNat_add]; rfl
    · by_cases e : j = i
      · subst e; nums; rw [ld_congr fun q _ _ => o5 q (by omega) (by omega), ld_congr fun q _ _ => o5 q (by omega) (by omega), ld_congr fun q _ _ => o5 q (by omega) (by omega), d4.1, d4.2.1, d4.2.2]; exact ⟨rfl, i0, rfl⟩
      · have := K.dev j (by omega); nums at this ⊢
        rw [ld_congr fun q _ _ => o6 q (by omega) (by omega) (by omega), ld_congr fun q _ _ => o6 q (by omega) (by omega) (by omega), ld_congr fun q _ _ => o6 q (by omega) (by omega) (by omega)]; exact this
    · by_cases e : j = i
      · subst e; rw [show Code.W + INFO + 32 + 16 * j = 2184183840 + 16 * j from rfl, ← hm5, slice_other _ _ _ _ _ (by omega), show 16 = 8 + 8 from rfl, slice_append, slice_other _ _ _ _ _ (by omega)]
        have a1 := slice_write m4 (2184183840 + 16 * j) (word v); have a2 := slice_write (write m4 (2184183840 + 16 * j) (word v)) (2184183840 + 16 * j + 8) (word (F.w8 (F.media j + 24)))
        rw [word_len] at a1 a2; rw [a1, a2, ← hv, i5]; unfold row; congr 1
        have b8 := (F.byte (F.media j + 5)).toNat_lt
        rw [word_two _ _ (by simp; omega) (by rw [r2]; unfold Firm.bytes Firm.w4; split; exact nat4_lt _ _; decide), r2]; simp
      · rw [slice_congr fun q i1 i2 => o6 q (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega)]; exact K.rows j (by omega)
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, i16, UInt64.reduceToNat]
  refine ⟨fun h => ⟨by decide +kernel, go _ rfl rfl ?_ rfl rfl⟩, fun h => go _ rfl rfl ?_ rfl rfl⟩
  · show (ld8 m4 2200969992 >>> 32).toNat = _; rw [i8]; unfold Firm.bytes; rw [if_pos (by omega)]
  · show UInt64.toNat 0 = _; unfold Firm.bytes; rw [if_neg (by omega)]; rfl
theorem one_device (A : F.Apart) {font i c s t} (h11 : c.reg 11 = UInt64.ofNat V) (K : Rows F P font i c.mem) (hi : i < F.devs) (hs : ¬F.Able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, t⟩)
    (k : ∀ c', c'.reg 11 = UInt64.ofNat V → Rows F P font (i + 1) c'.mem → Leads F P Good Q ⟨behind 107, c', s, t⟩) : Leads F P Good Q ⟨behind 107, c, s, t⟩ := by
  replace h11 : c.reg 11 = 2200961024 := by rw [h11]; decide
  have few := K.few
  have g := K.know.load.gate; have a := K.know.load.add; have d := ld_look K.know.boot 152 (by decide); have n1 := K.next; have n2 := K.count
  have hl := ld_look K.list (8 * i) (by omega)
  nums at g a n1 n2 hl; replace d : ld8 c.mem 2200965272 = F.fn 152 := d
  have dn : (UInt64.ofNat F.devs).toNat = F.devs := by simp; omega
  have di : (UInt64.ofNat i).toNat = i := by simp; omega
  have hz : ((2201026560 : UInt64) + UInt64.ofNat i <<< 3).toNat = 2201026560 + 8 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, di]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  generalize hx : UInt64.ofNat i = x at *
  rw [at_107]; apply does; unfold s107; walk [h11, n1, n2]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, dn, di]
  refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
  generalize (2201026560 : UInt64) + x <<< 3 = z at *
  apply does; unfold s107b; walk [h11, hz, hl, a, g, d]
  refine ⟨fun _ => ?_, by omega⟩
  have no : F.fn 152 ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call 108 rfl rfl (by decide +kernel) no (.open' i (V + 160) rfl hi (by show F.w8 _ = _; simp) (by show (2147492096 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K.know.load.disks (by show (2200961184 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) fun c1 s1 R => ?_
  obtain ⟨m1, e, R1⟩ := R.open' i (V + 160) rfl hi (by show F.w8 _ = _; simp) (by show (2147492096 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K.know.load.disks (by show (2200961184 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)
  have ok : F.able → c1.reg 0 = 0 := fun y => R.able y (.open' i (V + 160) rfl hi (by show F.w8 _ = _; simp) (by show (2147492096 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K.know.load.disks (by show (2200961184 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) (.inr (.inl rfl))
  subst e; unfold But at m1; nums at m1 R1
  have K1 : Rows F P font i c1.mem := K.but (fun x h => m1 x (by nums at h; omega)) (by omega)
  rw [at_108]; apply does; unfold s108
  by_cases r0 : c1.reg 0 = 0
  case neg => walk [r0]; exact ⟨by decide +kernel, hs (fun y => r0 (ok y.1)) _ K1.voice⟩
  have b1 := R1 r0; walk [r0, b1]
  have fx : F.Fixed (F.block i) 32 := .inr ⟨i, hi, .inl rfl⟩
  refine peek_ok A rfl rfl (by decide +kernel) K1.know.load.add K1.know.load.copy K1.know.load.gate fx (by decide) fun c2 m2 => ?_
  replace m2 : c2.mem = write c1.mem (V + 8704) (F.rd (F.block i) 32) := m2
  have l2 := rd_len F (F.block i) 32
  have y2 : slice c2.mem (V + 8704) 32 = F.rd (F.block i) 32 := by rw [m2]; have := slice_write c1.mem (V + 8704) (F.rd (F.block i) 32); rwa [l2] at this
  have K2 : Rows F P font i c2.mem := K1.but (fun x h => by rw [m2]; exact write_off _ _ _ _ (by rw [l2]; nums at *; omega)) (by omega)
  have b2 : ld8 c2.mem 2200961184 = F.block i := by rw [m2, ld_other _ _ _ _ (by rw [l2]; decide)]; exact b1
  have e2 : ld8 c2.mem 2200969736 = F.media i := ld_look y2 8 (by decide)
  have r2 : ld8 c2.mem 2200969752 = F.reads i := ld_look y2 24 (by decide)
  rw [at_109]; apply does; unfold s109; walk [e2]
  have fx : F.Fixed (F.media i) 32 := .inr ⟨i, hi, .inr rfl⟩
  refine peek_ok A rfl rfl (by decide +kernel) K2.know.load.add K2.know.load.copy K2.know.load.gate fx (by decide) fun c3 m3 => ?_
  replace m3 : c3.mem = write c2.mem (V + 8960) (F.rd (F.media i) 32) := m3
  have l3 := rd_len F (F.media i) 32
  have y3 : slice c3.mem (V + 8960) 32 = F.rd (F.media i) 32 := by rw [m3]; have := slice_write c2.mem (V + 8960) (F.rd (F.media i) 32); rwa [l3] at this
  have K3 : Rows F P font i c3.mem := K2.but (fun x h => by rw [m3]; exact write_off _ _ _ _ (by rw [l3]; nums at *; omega)) (by omega)
  have b3 : ld8 c3.mem 2200961184 = F.block i := by rw [m3, ld_other _ _ _ _ (by rw [l3]; decide)]; exact b2
  have r3 : ld8 c3.mem 2200969752 = F.reads i := by rw [m3, ld_other _ _ _ _ (by rw [l3]; decide)]; exact r2
  have n3 := K3.next; nums at n3; rw [hx] at n3
  exact note_device K3 hi y3 b3 r3 (by rw [hx]; exact n3) k
end Asm
