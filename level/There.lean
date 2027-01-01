-- SPDX-License-Identifier: GPL-2.0-only
import Joined
import Begin
/-! # There are such ways
`Handed` and `Taken` (Joined.lean) ask for much at once. Here it is shown that they ask for nothing that cannot be: for every memory of `sys` in which the page tables and the gates lie as they should, and for every program, there is a way into ring 3 and back (`rides_there`), and what the program has done to its memory is in the memory of `sys` afterwards. The firmware here has page tables that lead the first 64 GiB to themselves. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice)
open Proven.Top X86K JT
/-! ## Numbers in memory -/
/-- byte `k` of a long number -/
def digit (N k : Nat) : UInt8 := UInt8.ofNat (N / 256 ^ k)
theorem digit_nat (N k : Nat) : (digit N k).toNat = N / 256 ^ k % 256 := by unfold digit; exact UInt8.toNat_ofNat'
theorem word_digit {m : Mem} {a N k : Nat} (h : ∀ (i : Nat), i < 8 → m (a + i) = digit N (k + i)) : word m a = N / 256 ^ k % 2 ^ 64 := by
  have e : ∀ (i : Nat), i < 8 → (m (a + i)).toNat = N / 256 ^ k / 256 ^ i % 256 := fun i hi => by rw [h i hi, digit_nat, Nat.pow_add, Nat.div_div_eq_div_mul]
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  generalize N / 256 ^ k = M at *
  rw [word_eq]; simp only [Nat.reducePow, Nat.add_zero, Nat.div_one] at *; rw [e0, e1, e2, e3, e4, e5, e6, e7]; omega
theorem word_n8 (m : Mem) (a : Nat) : word m a = Sys.n8 m a := by rw [word_eq]; unfold Sys.n8; omega
theorem numbers_digit {L : List Nat} {m : Mem} {a j : Nat} (h : ∀ (i : Nat), i < 8 → m (a + i) = numbers L (8 * j + i)) (lt : L.getD j 0 < 2 ^ 64) : word m a = L.getD j 0 := by
  rw [word_digit (N := L.getD j 0) (k := 0) fun i hi => by rw [h i hi]; unfold numbers digit; rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega, Nat.zero_add]]
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt lt]
/-! ## The firmware's page tables: 64 pages of 1 GiB -/
def FW : Nat := 0x1500000
def fwByte (k : Nat) : UInt8 := if k < 0x1000 then numbers [FW + 0x1003] k else if k < 0x1200 then digit ((k - 0x1000) / 8 * 2 ^ 30 + 0x83) (k % 8) else 0
theorem fw_word {m : Mem} (h : ∀ (k : Nat), k < 0x2000 → m (FW + k) = fwByte k) : (∀ (i : Nat), i < 512 → word m (FW + i * 8) = if i = 0 then FW + 0x1003 else 0) ∧ (∀ (i : Nat), i < 512 → word m (FW + 0x1000 + i * 8) = if i < 64 then i * 2 ^ 30 + 0x83 else 0) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := numbers_digit (L := [FW + 0x1003]) (m := m) (a := FW + i * 8) (j := i) (fun k hk => by rw [Nat.add_assoc, h _ (by omega)]; unfold fwByte; rw [if_pos (by omega), Nat.mul_comm i 8]) (by rcases i with _ | i <;> simp [FW])
    rw [this]; rcases i with _ | i <;> simp
  · split
    · rw [word_digit (N := i * 2 ^ 30 + 0x83) (k := 0) fun k hk => by rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]; unfold fwByte; rw [if_neg (by omega), if_pos (by omega), show (0x1000 + (i * 8 + k) - 0x1000) / 8 = i by omega, show (0x1000 + (i * 8 + k)) % 8 = 0 + k by omega]]
      omega
    · rw [word_digit (N := 0) (k := 0) fun k hk => by rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]; unfold fwByte; rw [if_neg (by omega), if_neg (by omega)]; unfold digit; rw [Nat.zero_div]; rfl]
theorem fw_page {m : Mem} (h : ∀ (k : Nat), k < 0x2000 → m (FW + k) = fwByte k) (a : Nat) : translate m FW a = if a < 2 ^ 36 then some ⟨a, false, true, true⟩ else none := by
  obtain ⟨w4, w3⟩ := fw_word h
  have w4 := w4 (bits 39 9 a) (Nat.mod_lt _ (by decide)); have w3 := w3 (bits 30 9 a) (Nat.mod_lt _ (by decide))
  unfold translate; by_cases c : canonical a = true
  case neg => rw [if_neg c]; unfold canonical at c; rw [decide_eq_true_eq] at c; rw [if_neg (by omega)]
  rw [if_pos c]; unfold canonical at c; rw [decide_eq_true_eq] at c
  rw [show bits 12 40 FW * 4096 = FW by decide, walk]; dsimp only
  by_cases k4 : bits 39 9 a = 0
  case neg => rw [if_neg k4] at w4; rw [show bits (12 + 9 * 3) 9 a = bits 39 9 a from rfl, w4, if_pos (by decide), if_neg (by unfold bits at k4; omega)]
  rw [if_pos k4] at w4; rw [show bits (12 + 9 * 3) 9 a = bits 39 9 a from rfl, w4, if_neg (by decide), if_neg (by decide), show bits 12 40 (FW + 0x1003) * 4096 = FW + 0x1000 by decide, walk]; dsimp only
  rw [show bits (12 + 9 * 2) 9 a = bits 30 9 a from rfl, w3]
  by_cases k3 : bits 30 9 a < 64
  case neg => rw [if_neg k3, if_pos (by decide), if_neg (by unfold bits at k3; omega)]
  have all : ∀ (k : Fin 64), (bit 0 (k.val * 2 ^ 30 + 0x83) = true) ∧ (bit 1 (k.val * 2 ^ 30 + 0x83) = true) ∧ (bit 2 (k.val * 2 ^ 30 + 0x83) = false) ∧ (bit 7 (k.val * 2 ^ 30 + 0x83) = true) ∧ (bit 63 (k.val * 2 ^ 30 + 0x83) = false) ∧ (bits 0 52 (k.val * 2 ^ 30 + 0x83) / 2 ^ 30 = k.val) := by decide +kernel
  obtain ⟨e0, e1, e2, e7, e63, e⟩ := all ⟨bits 30 9 a, k3⟩; dsimp only at e0 e1 e2 e7 e63 e
  rw [if_pos k3, show 12 + 9 * 2 = 30 from rfl, e0, e1, e2, e7, e63, e, if_neg (by decide), if_pos (by decide), if_pos (by unfold bits at k3 k4; omega)]
  rw [show bits 30 9 a * 2 ^ 30 + a % 2 ^ 30 = a by unfold bits at *; omega]; rfl
/-! ## A machine at `once`, for any memory of `sys` -/
/-- the two numbers for `lgdt` and `lidt` at BOSS + 0x3000 -/
def points (B k : Nat) : UInt8 := if k < 16 then digit (55 + 65536 * (B + 0x8000)) k else digit (4095 + 65536 * (B + 0x9000)) (k - 16)
/-- the frame that around.S makes of a context; an address that is none: 0 -/
def frameOf (m : Sys.Mem) (j : Nat) : Frame := ⟨if canonical (Sys.kept m j 16) then Sys.kept m j 16 else 0, 0x23, (Sys.kept m j 17 &&& 0x254DD5) ||| 0x202, Sys.kept m j 4, 0x1B⟩
def regsOf (m : Sys.Mem) (j i : Nat) : UInt64 := UInt64.ofNat (Sys.kept m j i)
/-- the 22 numbers of 8 bytes on the stack, from below -/
def onStack (m : Sys.Mem) (j : Nat) : List Nat := (order.reverse.map fun i => Sys.kept m j i) ++ [0, 0, (frameOf m j).rip, 0x23, (frameOf m j).flags, Sys.kept m j 4, 0x1B]
def memAt (R B j : Nat) (m : Sys.Mem) (q : Nat) : UInt8 :=
  if R ≤ q ∧ q < R + 0x12000000 then m (q - R)
  else if B + 0x3000 ≤ q ∧ q < B + 0x3020 then points B (q - (B + 0x3000))
  else if B + 0x4000 ≤ q ∧ q < B + 0x5200 then codeByte (q - (B + 0x4000))
  else if B + 0x8000 ≤ q ∧ q < B + 0xA000 then m (Sys.BOS + (q - B))
  else if B + 0x20F50 ≤ q ∧ q < B + 0x21000 then numbers (onStack m j) (q - (B + 0x20F50))
  else if FW ≤ q ∧ q < FW + 0x2000 then fwByte (q - FW)
  else 0
def sAt (R B j : Nat) (m : Sys.Mem) : State MachineData := ⟨⟨B + 0x508F, 0x38, 0x2, B + 0x20F50, 0x30⟩, { regs := { rdi := UInt64.ofNat (R + Sys.TAB j), rsi := UInt64.ofNat (B + 0x8000), rbx := UInt64.ofNat (B + 0x3000), r13 := UInt64.ofNat (B + 0x20F50), r14 := 0x340624 } },
  ⟨0x80010033, FW, 0x40624, 0xD01, 0x10, 0x1600000, 0x47, 0x1610000, 0xFFF, 0, 0, 0, 0x400, 36⟩, memAt R B j m, ⟨⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩, ⟨0x30, 0, 0⟩⟩⟩
theorem kept_lt (m : Sys.Mem) (j i : Nat) : Sys.kept m j i < 2 ^ 64 := Sys.n8_lt _ _
theorem flags_ok (x : Nat) : (bits 19 2 ((x &&& 0x254DD5) ||| 0x202) = 0) ∧ (loaded ((x &&& 0x254DD5) ||| 0x202) = (x &&& 0x254DD5) ||| 0x202) ∧ ((x &&& 0x254DD5) ||| 0x202 < 2 ^ 64) := by
  refine ⟨?_, ?_, Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)⟩
  · unfold bits; rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib, show 0x202 >>> 19 = 0 by decide, Nat.or_zero, Nat.and_mod_two_pow, show 0x254DD5 >>> 19 % 2 ^ 2 = 0 by decide, Nat.and_zero]
  · unfold loaded; rw [Nat.and_or_distrib_right, Nat.and_assoc, show 0x254DD5 &&& 0x3D7FD5 = 0x254DD5 by decide, show 0x202 &&& 0x3D7FD5 = 0x200 by decide, Nat.or_assoc, show 0x200 ||| 2 = 0x202 by decide]
theorem handed_there {R B j : Nat} {m : Sys.Mem} (hj : j < 4) (apart : R + 0x12000000 ≤ B ∨ B + 0x200000 ≤ R) (high : (R + 0x12000000 ≤ 2 ^ 36) ∧ (B + 0x200000 ≤ 2 ^ 36)) (low : (FW + 0x2000 ≤ R) ∧ (FW + 0x2000 ≤ B)) :
    Handed 36 R B j (B + 0x3000) m (sAt R B j m) (frameOf m j) (regsOf m j) := by
  have fw : FW = 0x1500000 := rfl; have tb : R + Sys.TAB j + 16384 ≤ R + 0x12000000 := by unfold Sys.TAB; omega
  have at' : ∀ {q : Nat} {x : UInt8}, memAt R B j m q = x → (sAt R B j m).mem q = x := fun h => h
  have pt : ∀ (k : Nat), k < 32 → (sAt R B j m).mem (B + 0x3000 + k) = points B k := fun k hk => at' (by unfold memAt; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
  have low' : ∀ (a : Nat), early (Sys.pl R B j) (Sys.ways B) (B + 0x3000) a = true → (a < 2 ^ 36) ∧ (FW + 0x2000 ≤ a) := fun a h => by
    have h : (B + 0x4000 ≤ a ∧ a < B + 0x4000 + 0x1200) ∨ (R + Sys.TAB j ≤ a ∧ a < R + Sys.TAB j + 16384) ∨ (B + 0x8000 ≤ a ∧ a < B + 0x8000 + 56) ∨ (B + 0x3000 ≤ a ∧ a < B + 0x3000 + 26) := of_decide_eq_true h
    omega
  have fm : ∀ (k : Nat), k < 0x2000 → (sAt R B j m).mem (FW + k) = fwByte k := fun k hk => at' (by unfold memAt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
  have T := fw_page fm
  have fl := flags_ok (Sys.kept m j 17)
  have num : ∀ (n : Nat), n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have st : ∀ (i : Nat), i < 22 → (onStack m j).getD i 0 < 2 ^ 64 → word (sAt R B j m).mem (B + 0x20F50 + 8 * i) = (onStack m j).getD i 0 := fun i hi lt => numbers_digit (fun k hk => at' (by unfold memAt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show B + 0x20F50 + 8 * i + k - (B + 0x20F50) = 8 * i + k by omega])) lt
  have rip : (frameOf m j).rip < 2 ^ 64 := by unfold frameOf; dsimp only; split; exact kept_lt _ _ _; decide
  refine ⟨apart, ⟨by decide, high.1, high.2⟩, fun i hi => at' (by unfold memAt; rw [if_pos (by omega), Nat.add_sub_cancel_left]), fun i h1 h2 => at' (by unfold memAt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]),
    fun o l h i hi => ?_, ⟨by omega, by omega⟩, ?_, ?_, ⟨(by show 0x38 % 4 = 0; decide), ⟨fun a h => ?_, fun a r e h => ?_, fun a h => ?_⟩, fun m' h => ?_, (by show bit 14 0x2 = false; decide), ⟨(by show bit 31 0x80010033 = true; decide), (by show (bit 12 0x40624 = false) ∧ (bit 17 0x40624 = false) ∧ (bits 20 4 0x40624 = 0); decide), (by show (bit 8 0xD01 = true) ∧ (bit 10 0xD01 = true); decide), (by show bit 13 0x400 = false; decide), rfl⟩⟩,
    rfl, num _ (by omega), num _ (by omega), num _ (by omega), num _ (by omega), (by show (0x340624 : UInt64).toNat ∈ cr4s; decide), ⟨(by show B + 0x21000 - 176 ≤ B + 0x20F50; omega), (by show B + 0x20F50 ≤ B + 0x21000 - 40; omega), (by show (B + 0x21000 - 40 - (B + 0x20F50)) % 8 = 0; omega)⟩,
    ?_, ⟨fun i _ _ => num _ (kept_lt _ _ _), rfl, rfl, fun h => if_pos h⟩, ⟨rfl, rfl, ?_, fl.2.1, rip, (by show 0x23 < 2 ^ 64; decide), fl.2.2, kept_lt _ _ _, (by show 0x1B < 2 ^ 64; decide)⟩⟩
  · have e := way_end h; have c := List.all_eq_true.1 code_ok o (List.mem_range.2 (by omega)); rw [h] at c; dsimp only at c
    have c := of_decide_eq_true (List.all_eq_true.1 c i (List.mem_range.2 hi)); rw [List.getElem?_eq_getElem hi] at c
    exact at' (by unfold memAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show B + 0x4000 + o + i - (B + 0x4000) = o + i by omega]; exact (Option.some.inj c).symm)
  · have p : ∀ (k : Nat), k + 8 ≤ 16 → word (sAt R B j m).mem (B + 0x3000 + k) = (55 + 65536 * (B + 0x8000)) / 256 ^ k % 2 ^ 64 := fun k hk => word_digit fun i hi => by rw [Nat.add_assoc, pt _ (by omega)]; unfold points; rw [if_pos (by omega)]
    have p0 := p 0 (by decide); have p2 := p 2 (by decide); rw [Nat.add_zero] at p0; rw [p0, p2]; omega
  · have p : ∀ (k : Nat), k + 8 ≤ 16 → word (sAt R B j m).mem (B + 0x3000 + 16 + k) = (4095 + 65536 * (B + 0x9000)) / 256 ^ k % 2 ^ 64 := fun k hk => word_digit fun i hi => by rw [Nat.add_assoc, Nat.add_assoc, pt _ (by omega)]; unfold points; rw [if_neg (by omega)]; congr 1; omega
    have p0 := p 0 (by decide); have p2 := p 2 (by decide); rw [Nat.add_zero] at p0; rw [p0, p2]; omega
  · have := low' a h; exact ⟨_, (T a).trans (if_pos this.1), rfl, rfl, rfl⟩
  · have e := (T a).symm.trans e; split at e
    · cases e; rfl
    · cases e
  · have := low' a h; omega
  · refine funext fun a => (fw_page (m := m') (fun k hk => (h _ ?_).trans (fm k hk)) a).trans (T a).symm
    cases z : early (Sys.pl R B j) (Sys.ways B) (B + 0x3000) (FW + k) with | false => rfl | true => have := low' _ z; omega
  · have w : ∀ (k i : Nat), k + 8 * i = 176 → i < 22 → word (sAt R B j m).mem (B + 0x21000 - k) = word (sAt R B j m).mem (B + 0x20F50 + 8 * i) := fun k i h1 h2 => by congr 1; omega
    refine ⟨(w 8 21 rfl (by decide)).trans (st 21 (by decide) (by show 0x1B < 2 ^ 64; decide)), (w 16 20 rfl (by decide)).trans (st 20 (by decide) (kept_lt _ _ _)), (w 24 19 rfl (by decide)).trans (st 19 (by decide) fl.2.2), (w 32 18 rfl (by decide)).trans (st 18 (by decide) (by show 0x23 < 2 ^ 64; decide)),
      (w 40 17 rfl (by decide)).trans (st 17 (by decide) rip), (w 48 16 rfl (by decide)).trans (st 16 (by decide) (by show 0 < 2 ^ 64; decide)), (w 56 15 rfl (by decide)).trans (st 15 (by decide) (by show 0 < 2 ^ 64; decide)), fun i hi => ?_⟩
    have e : (onStack m j).getD (14 - i) 0 = Sys.kept m j (order[i]'hi) := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have k := st (14 - i) (by omega) (by rw [e]; exact kept_lt _ _ _)
    unfold read8 regsOf; rw [show B + 0x21000 - 56 - 8 * (i + 1) = B + 0x20F50 + 8 * (14 - i) by omega, k, e]
  · unfold plain; rw [decide_eq_true_eq]; refine ⟨?_, fl.1⟩; unfold frameOf; dsimp only; split; assumption; decide
/-! ## The run -/
section
variable {X : Type _} {P : X → State MachineData → State MachineData} {base : Nat}
theorem Star.append {s t u : State MachineData} (h : Star P base s t) (g : Star P base t u) : Star P base s u := by
  induction h with
  | here => exact g
  | more m _ ih => exact .more m (ih g)
theorem Star.last {s t u : State MachineData} (h : Star P base s t) (g : Moves P base t u) : Star P base s u := h.append (.more g (.here _))
/-- steps of our code, in ring 0, are steps of the machine -/
theorem star_steps {J : State MachineData → Prop} (j0 : ∀ (t : State MachineData), J t → t.ring = 0) (c : Nat → Choice) {s : State MachineData} : ∀ (n : Nat) {t : State MachineData}, steps (ours' base) c n s = some t → (∀ (j : Nat), j ≤ n → ∃ u, (steps (ours' base) c j s = some u) ∧ (J u)) → Star P base s t := by
  intro n; induction n with
  | zero => intro t h _; cases h; exact .here _
  | succ n ih =>
    intro t h k; obtain ⟨u, u1, u2⟩ := k n (by omega)
    have e : (steps (ours' base) c n s).bind (step (ours' base) (c n)) = some t := h
    rw [u1] at e; exact (ih u1 fun j hj => k j (by omega)).last (.ours (c n) (j0 u u2) e)
theorem star_comes {J Q : State MachineData → Prop} (j0 : ∀ (t : State MachineData), J t → t.ring = 0) {s : State MachineData} (h : Comes (ours' base) J s Q) : ∃ (t : State MachineData), (Star P base s t) ∧ (J t) ∧ (Q t) := by
  obtain ⟨n, t, h1, h2, h3⟩ := h fun _ => zeros; obtain ⟨u, k1, k2⟩ := h3 n (Nat.le_refl n); cases h1.symm.trans k1; exact ⟨t, star_steps j0 _ n h1 h3, k2, h2⟩
/-- the program makes these of its instructions, one after the other -/
def runs_on (P : X → State MachineData → State MachineData) (xs : List X) (s : State MachineData) : State MachineData := xs.foldl (fun s x => P x s) s
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways}
theorem Inside.all (F : Fits phys p w) (room : w.stubs + 0x1200 ≤ p.boss + 2097152) (k : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {v : State MachineData} : ∀ (xs : List X) {z : State MachineData}, Inside P phys p w v z → (Inside P phys p w v (runs_on P xs z)) ∧ (Star P base z (runs_on P xs z)) := by
  intro xs; induction xs with
  | nil => exact fun I => ⟨I, .here _⟩
  | cons x xs ih => intro z I; obtain ⟨a, b⟩ := ih (I.on F room k wide x); exact ⟨a, .more (.own x I.ring) b⟩
/-- **there is such a way, whatever the program does**: from `s` into ring 3, at `v`; there any instructions `xs` of the program; a trap `num`, for example `int 0x80` or an interrupt; and to the end of `save`, with what the program has left -/
theorem there (F : Fits phys p w) {x : Nat} (Pl : Placed p w x) {s : State MachineData} (Fw : Firmware phys (early p w x) s) (L : Laid p w x s.mem) (ip : s.at'.rip = w.stubs + 0x108F)
    (di : (rg s.others 7).toNat = p.tables) (si : (rg s.others 6).toNat = w.gdt) (bx : (rg s.others 3).toNat = x) (r13 : (rg s.others 13).toNat = w.stack - 176) (r14 : (rg s.others 14).toNat ∈ cr4s) (sp : (w.stack - 176 ≤ s.at'.rsp) ∧ (s.at'.rsp ≤ w.stack - 40) ∧ ((w.stack - 40 - s.at'.rsp) % 8 = 0))
    {f : Frame} {regs : Nat → UInt64} {n : Nat} {code : Option Nat} (St : Stopped w.stack s.mem f regs n code) (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) (fw : Wide f)
    (k : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') (xs : List X)
    (why : Cause) (num : Nat) (rip : State MachineData → Nat) (hn : num < 256) (ns : stops num = false) (nc : coded num = false) (asked : why = .asked → (num = 128) ∧ (∀ z, rip z = z.at'.rip + 2)) (other : why = .other → ∀ z, rip z = z.at'.rip) :
    ∃ (v e : State MachineData), (v.at' = f) ∧ (v.ring = 3) ∧ (Tables p v.mem) ∧ (v.rights.cr3 = p.tables) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regs i) ∧ (∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 48 ≤ q) → v.mem q = s.mem q) ∧
      (rip (runs_on P xs v) < 2 ^ 64 → (Star P w.stubs s e) ∧ (e.ring = 0) ∧ (e.at'.rip = w.stubs + 0x1017) ∧ (Stopped w.stack e.mem { (runs_on P xs v).at' with rip := rip (runs_on P xs v) } (rg (runs_on P xs v).others) num none) ∧
      (∀ (q : Nat), (q < w.stack - 176 ∨ w.stack ≤ q) → e.mem q = (runs_on P xs v).mem q)) := by
  have room := Pl.room.1
  obtain ⟨u, r1, u0, v, g1, g2, g3, g4, _, _, g6, g7, g8, g9, g10, g11⟩ := star_comes (P := P) (fun _ h => h) (start_way F Pl Fw L ip di si bx r13 r14 sp St hc hs hp hf)
  have I : Inside P phys p w v v := ⟨.here v, g3, g6, g7, g2 ▸ fw, rfl, g9, by rw [g11]; rfl, fun _ _ => rfl⟩
  obtain ⟨Z, r2⟩ := I.all F room k wide xs
  by_cases small : rip (runs_on P xs v) < 2 ^ 64
  case neg => exact ⟨v, v, g2, g3, g9, by rw [g11]; rfl, g4, g8, fun h => absurd h small⟩
  have wd := Z.wide; have cn : (none : Option Nat).isSome = coded num := by rw [nc]; rfl
  have T := trap_good Z.good Z.ring why num (rip (runs_on P xs v)) none hn fun h => (asked h).1
  obtain ⟨e, r4, _, M, S, h3, _, _, _, _, _, h4⟩ := star_comes (P := P) (fun _ M => M.ring) (up_way Z.ready Z.good Z.ring hn ns cn T ⟨small, wd.2.1, wd.2.2.1, wd.2.2.2.1, wd.2.2.2.2, fun _ h => by cases h⟩)
  refine ⟨v, e, g2, g3, g9, by rw [g11]; rfl, g4, g8, fun _ => ⟨?_, M.ring, h3, S, h4⟩⟩
  refine ((r1.last (.ours zeros u0 (g1 _))).append r2).append (.more (.trap why num _ none Z.ring hn small (fun h => ⟨(asked h).2 _, rfl⟩) (fun h => other h _) cn (fun _ h => by cases h) T) r4)
/-! ## And in the memory of `sys` -/
/-- what around.S makes of it: the memory of the machine, the context from the stack, the old page tables -/
def takenOf (R B j : Nat) (m : Sys.Mem) (e : State MachineData) : Sys.Mem := fun i =>
  if 0x12000000 ≤ i then m i
  else if Sys.TAB j ≤ i ∧ i < Sys.TAB j + 16384 then m i
  else if Sys.PRC j + 832 ≤ i ∧ i < Sys.PRC j + 832 + 176 then
    let k := (i - (Sys.PRC j + 832)) / 8; let b := (i - (Sys.PRC j + 832)) % 8
    let at' := fun (n : Nat) => e.mem (B + 0x21000 - n + b)
    if k = 4 then at' 16 else if k < 4 then at' (64 + 8 * k) else if k < 16 then at' (56 + 8 * k) else if k = 16 then at' 40 else if k = 17 then at' 24 else if k = 18 then at' 56 else if k = 19 then at' 48 else if k = 21 then at' 32 else 0
  else e.mem (R + i)
theorem taken_there {R B j : Nat} (hj : j < 4) (m : Sys.Mem) (e : State MachineData) : Taken R B j m (takenOf R B j m e) e := by
  have pr : Sys.PRC j + 1024 ≤ Sys.TAB j ∧ Sys.TAB j + 16384 ≤ 0x12000000 := by unfold Sys.PRC Sys.TAB; omega
  refine ⟨fun i h1 h2 h3 => ?_, fun i h1 h2 => ?_, fun i h => ?_, fun f regs n code S => ?_⟩
  · unfold takenOf; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold takenOf; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  · unfold takenOf; rw [if_pos h]
  · have get : ∀ (k n : Nat), k < 22 → (∀ (b : Nat), b < 8 → takenOf R B j m e (Sys.PRC j + 832 + 8 * k + b) = e.mem (B + 0x21000 - n + b)) → Sys.kept (takenOf R B j m e) j k = word e.mem (B + 0x21000 - n) := fun k n hk h => by
      unfold Sys.kept; rw [← word_n8]; exact word_congr h
    have un : ∀ (k b : Nat), k < 22 → b < 8 → takenOf R B j m e (Sys.PRC j + 832 + 8 * k + b) = (let at' := fun (n : Nat) => e.mem (B + 0x21000 - n + b)
        if k = 4 then at' 16 else if k < 4 then at' (64 + 8 * k) else if k < 16 then at' (56 + 8 * k) else if k = 16 then at' 40 else if k = 17 then at' 24 else if k = 18 then at' 56 else if k = 19 then at' 48 else if k = 21 then at' 32 else 0) := fun k b hk hb => by
      unfold takenOf; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
      rw [show (Sys.PRC j + 832 + 8 * k + b - (Sys.PRC j + 832)) / 8 = k by omega, show (Sys.PRC j + 832 + 8 * k + b - (Sys.PRC j + 832)) % 8 = b by omega]
    refine ⟨fun i hi ne => ?_, (get 4 16 (by decide) fun b hb => un 4 b (by decide) hb).trans S.rsp, (get 16 40 (by decide) fun b hb => un 16 b (by decide) hb).trans S.rip, (get 17 24 (by decide) fun b hb => un 17 b (by decide) hb).trans S.flags,
      (get 18 56 (by decide) fun b hb => un 18 b (by decide) hb).trans S.number, (get 19 48 (by decide) fun b hb => un 19 b (by decide) hb).trans S.code, (get 21 32 (by decide) fun b hb => un 21 b (by decide) hb).trans S.cs⟩
    have g := get i (if i < 4 then 64 + 8 * i else 56 + 8 * i) (by omega) fun b hb => by
      rw [un i b (by omega) hb]; dsimp only; rw [if_neg ne, if_pos hi]; split <;> rfl
    rw [g, ← read8_nat]
    have : ∀ (q : Nat) (h : q < 15), order[q]'h = i → (if i < 4 then 64 + 8 * i else 56 + 8 * i) = 56 + 8 * (q + 1) → (read8 e.mem (B + 0x21000 - if i < 4 then 64 + 8 * i else 56 + 8 * i)).toNat = (regs i).toNat := fun q h a b => by
      rw [b, ← a, ← S.regs q h, Nat.sub_add_eq]
    by_cases lt : i < 4
    · exact this i (by omega) (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl) (by rw [if_pos lt]; omega)
    · exact this (i - 1) (by omega) (by rcases (by omega : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) (by rw [if_neg lt]; omega)
/-- **there is a record 9 for every memory of `sys` that is ready for process `j`, and every program**: it begins with the registers of the context, runs the instructions `xs`, and asks (`int 0x80`) or is interrupted; its registers and the place where it stands are in the context then, and what it has written to its memory is there. Where it begins, its memory is what `sys` has there -/
theorem rides_all (own : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {m : Sys.Mem} {j : Nat} (hj : j < 4) (Rt : Sys.Right m j)
    (apart : Sys.real m + 0x12000000 ≤ Sys.n8 m (Sys.CEL + 56) ∨ Sys.n8 m (Sys.CEL + 56) + 0x200000 ≤ Sys.real m) (high : (Sys.real m + 0x12000000 ≤ 2 ^ 36) ∧ (Sys.n8 m (Sys.CEL + 56) + 0x200000 ≤ 2 ^ 36)) (low : (FW + 0x2000 ≤ Sys.real m) ∧ (FW + 0x2000 ≤ Sys.n8 m (Sys.CEL + 56)))
    (xs : List X) (why : Cause) (num : Nat) (rip : State MachineData → Nat) (hn : num < 256) (ns : stops num = false) (nc : coded num = false) (asked : why = .asked → (num = 128) ∧ (∀ z, rip z = z.at'.rip + 2)) (other : why = .other → ∀ z, rip z = z.at'.rip) :
    ∃ (v : State MachineData), (v.at' = frameOf m j) ∧ (v.ring = 3) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regsOf m j i) ∧ (Tables (Sys.pl (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) j) v.mem) ∧ (v.rights.cr3 = Sys.real m + Sys.TAB j) ∧ (∀ (i : Nat), i < 0x4000000 → v.mem (Sys.real m + Sys.MEM j + i) = m (Sys.MEM j + i)) ∧ (rip (runs_on P xs v) < 2 ^ 64 →
      ∃ (m9 : Sys.Mem), (Rides P 36 (Sys.PRC j) (Sys.TAB j) m m9) ∧ (Sys.kept m9 j 18 = num) ∧ (Sys.kept m9 j 16 = rip (runs_on P xs v)) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → Sys.kept m9 j i = (rg (runs_on P xs v).others i).toNat) ∧ (∀ (i : Nat), i < 0x4000000 → m9 (Sys.MEM j + i) = (runs_on P xs v).mem (Sys.real m + Sys.MEM j + i))) := by
  obtain ⟨r1, r2, r3, _, gt⟩ := Rt
  obtain ⟨sm, g⟩ := places_good hj r1 (Sys.n8_lt _ _) r2
  have H := handed_there (m := m) hj apart high low
  obtain ⟨v, e, h1, h2, h3, h4, h5, h6, h7⟩ := there (H.fits hj sm g) (H.placed hj g) H.firmware (H.laid hj r3 gt) H.rip H.rdi H.rsi H.rbx H.r13 H.r14 H.rsp H.stopped H.ring3.1 H.ring3.2.1 H.ring3.2.2.1 H.ring3.2.2.2.1 H.ring3.2.2.2.2 own wide xs why num rip hn ns nc asked other
  have pr : Sys.TAB j + 16384 ≤ Sys.MEM j ∧ Sys.PRC j + 1024 ≤ Sys.MEM j ∧ Sys.MEM j + 0x4000000 ≤ 0x12000000 := by unfold Sys.PRC Sys.TAB Sys.MEM; omega
  refine ⟨v, h1, h2, h5, h3, h4, fun i hi => ?_, fun small => ?_⟩
  · refine (h6 _ (.inr ?_) ?_).trans ((congrArg _ (Nat.add_assoc _ _ _)).trans (H.memory _ (by omega)))
    · show Sys.real m + Sys.TAB j + 16384 ≤ _; omega
    · show _ < Sys.n8 m (Sys.CEL + 56) + 0x8000 + 8 ∨ Sys.n8 m (Sys.CEL + 56) + 0x8000 + 48 ≤ _; omega
  obtain ⟨k1, k2, k3, k4, k5⟩ := h7 small
  have T := taken_there (R := Sys.real m) (B := Sys.n8 m (Sys.CEL + 56)) hj m e
  obtain ⟨c1, _, c3, _, c5, _⟩ := T.context _ _ _ _ k4
  refine ⟨_, ⟨j, _, _, e, _, _, hj, rfl, rfl, H, k1, k2, k3, T⟩, c5, c3, c1, fun i hi => ?_⟩
  rw [T.memory _ (by omega) (by omega) (by omega), ← Nat.add_assoc]
  exact k5 _ (by show _ < Sys.n8 m (Sys.CEL + 56) + 0x21000 - 176 ∨ Sys.n8 m (Sys.CEL + 56) + 0x21000 ≤ _; omega)
/-- the same, without these two -/
theorem rides_there (own : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {m : Sys.Mem} {j : Nat} (hj : j < 4) (Rt : Sys.Right m j)
    (apart : Sys.real m + 0x12000000 ≤ Sys.n8 m (Sys.CEL + 56) ∨ Sys.n8 m (Sys.CEL + 56) + 0x200000 ≤ Sys.real m) (high : (Sys.real m + 0x12000000 ≤ 2 ^ 36) ∧ (Sys.n8 m (Sys.CEL + 56) + 0x200000 ≤ 2 ^ 36)) (low : (FW + 0x2000 ≤ Sys.real m) ∧ (FW + 0x2000 ≤ Sys.n8 m (Sys.CEL + 56)))
    (xs : List X) (why : Cause) (num : Nat) (rip : State MachineData → Nat) (hn : num < 256) (ns : stops num = false) (nc : coded num = false) (asked : why = .asked → (num = 128) ∧ (∀ z, rip z = z.at'.rip + 2)) (other : why = .other → ∀ z, rip z = z.at'.rip) :
    ∃ (v : State MachineData), (v.at' = frameOf m j) ∧ (v.ring = 3) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regsOf m j i) ∧ (Tables (Sys.pl (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) j) v.mem) ∧ (v.rights.cr3 = Sys.real m + Sys.TAB j) ∧ (rip (runs_on P xs v) < 2 ^ 64 →
      ∃ (m9 : Sys.Mem), (Rides P 36 (Sys.PRC j) (Sys.TAB j) m m9) ∧ (Sys.kept m9 j 18 = num) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → Sys.kept m9 j i = (rg (runs_on P xs v).others i).toNat) ∧ (∀ (i : Nat), i < 0x4000000 → m9 (Sys.MEM j + i) = (runs_on P xs v).mem (Sys.real m + Sys.MEM j + i))) := by
  obtain ⟨v, h1, h2, h3, h4, h5, _, h7⟩ := rides_all own wide hj Rt apart high low xs why num rip hn ns nc asked other
  exact ⟨v, h1, h2, h3, h4, h5, fun small => by obtain ⟨m9, k1, k2, _, k4, k5⟩ := h7 small; exact ⟨m9, k1, k2, k4, k5⟩⟩
end
/-! ## A program that does something -/
theorem last_step {m : Mem} {t E A : Nat} {q : Page} (h : word m (t + 128) = E) (e : E = A + 9223372036854776039) (a : A % 2097152 = 0) (l : A < 2 ^ 52) : walk m 2 t 0x82000000 q = some ⟨A, q.user, q.write, false⟩ := by
  have b0 : bit 0 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b1 : bit 1 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b2 : bit 2 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b7 : bit 7 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have b63 : bit 63 E = true := by unfold bit; rw [decide_eq_true_eq]; omega
  have pl : bits 0 52 E / 2097152 * 2097152 + 0 = A := by unfold bits; omega
  clear e a l
  rw [walk]; dsimp only; rw [show bits (12 + 9 * 1) 9 0x82000000 * 8 = 128 by decide, h, b0, b1, b2, b7, b63, show 0x82000000 % 2 ^ (12 + 9 * 1) = 0 by decide, show 2 ^ (12 + 9 * 1) = 2097152 by decide, pl]; simp
/-- its first byte to write, 0x82000000, lies where the output begins -/
theorem output_page {phys : Nat} {p : Box.Places} {w : Gat.Ways} (F : Fits phys p w) {m : Mem} (T : Tables p m) : translate m p.tables 0x82000000 = some ⟨p.output, true, true, false⟩ := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := F.places.aligned; obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := F.places.low; simp only [Nat.reduceMul] at a1 a2 a3 a4 a5
  have W := fun i hi => word_marks F T (i := i) hi
  have w4 := W 0 (by decide); have w3 := W 514 (by decide); have w2 := W 1040 (by decide)
  unfold Box.ent at w4 w3 w2
  rw [if_pos (by decide), if_pos rfl, marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w4
  rw [if_neg (by decide), if_pos (by decide), if_pos (by decide), marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w3
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)] at w2
  unfold translate; rw [ite_eq_left (by decide), show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega]
  rw [step_table (l := 3) (t := p.tables) (A := p.tables + 4096) (by rw [show bits (12 + 9 * 3) 9 0x82000000 = 0 by decide]; exact w4) (.inl rfl) (by omega) (by omega) (by decide)]
  rw [step_table (l := 2) (t := p.tables + 4096) (A := p.tables + 8192) (by rw [show bits (12 + 9 * 2) 9 0x82000000 = 2 by decide, show p.tables + 4096 + 2 * 8 = p.tables + 514 * 8 by omega]; exact w3) (.inl rfl) (by omega) (by omega) (by decide)]
  have u2 : ∀ {A : Nat}, A % 4096 = 0 → (bit 2 (A + 103) = true) ∧ (bit 1 (A + 103) = true) := fun h => by unfold bit; rw [decide_eq_true_eq, decide_eq_true_eq]; omega
  have g1 := u2 (show (p.tables + 4096) % 4096 = 0 by omega); have g2 := u2 (show (p.tables + 8192) % 4096 = 0 by omega)
  refine (last_step (A := p.output) ((congrArg (word m) (show p.tables + 8192 + 128 = p.tables + 1040 * 8 by omega)).trans w2) ?_ a4 (by omega)).trans ?_
  · generalize hz : p.output + (1040 - 1024 - 16) * 2097152 + 9223372036854775943 = z
    have : z = (p.output + 9223372036854775808) + 135 := by omega
    rw [this, marks_add (by omega) (by decide) (by decide), show 135 ||| 0x60 = 231 by decide]
  · dsimp only; rw [g1.1, g1.2, g2.1, g2.2]; rfl
/-- a processor with one instruction: it writes the letter A to 0x82000000, if the page tables let it, and goes two bytes on -/
def letterA (_ : Unit) (s : State MachineData) : State MachineData :=
  { s with at' := { s.at' with rip := (s.at'.rip + 2) % 2 ^ 64 }, mem := fun q => match translate s.mem s.rights.cr3 0x82000000 with | some p => if p.user && p.write && p.place == q then 65 else s.mem q | none => s.mem q }
theorem letterA_own : Own letterA where
  ring := fun _ _ h => h
  segments := fun _ _ _ _ => ⟨rfl, rfl⟩
  flags := fun _ _ _ => rfl
  rights := fun _ _ _ => rfl
  writes := fun _ s r q no => by
    show (match translate s.mem s.rights.cr3 0x82000000 with | some p => if p.user && p.write && p.place == q then 65 else s.mem q | none => s.mem q) = _
    split
    · rename_i p e; rw [if_neg]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact no ⟨0x82000000, ⟨p, e, h.1.1, h.1.2⟩, p, e, h.2⟩
    · rfl
  reads := fun _ s t r ⟨e1, e2, e3, e4, e5, e6⟩ => by
    refine ⟨by show ({ t.at' with rip := (t.at'.rip + 2) % 2 ^ 64 } : Frame) = { s.at' with rip := (s.at'.rip + 2) % 2 ^ 64 }; rw [e1], e2, fun a p h u => ?_, e6⟩
    show (match translate t.mem t.rights.cr3 0x82000000 with | some g => if g.user && g.write && g.place == p.place then 65 else t.mem p.place | none => t.mem p.place) = (match translate s.mem s.rights.cr3 0x82000000 with | some g => if g.user && g.write && g.place == p.place then 65 else s.mem p.place | none => s.mem p.place)
    rw [e4, e5 a p h u]
theorem letterA_wide (x : Unit) (s : State MachineData) (_ : s.ring = 3) (h : Wide s.at') : Wide (letterA x s).at' := ⟨Nat.mod_lt _ (by decide), h.2⟩
end Level
