-- SPDX-License-Identifier: GPL-2.0-only
import Called
/-! # The records that read a block: 4 and 15
What the machine code of sandbox/base.lean does around the firmware's `ReadBlocks`: which disk, which block, where to, and what comes of the answer. Assumed is `Reply`: what the firmware's function does when it is called like this, through the gate of start/entry.S. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
/-- block by block, what lies on each disk -/
abbrev Disks := Nat → Nat → List UInt8
/-- **the firmware, as the base has found it at the start**: the gate; `add` leads from an address here to the real one; how many disks there are, and for each: its protocol, its number (MediaId) and its two functions -/
class Firm where
  (gate add : UInt64)
  disks : Nat
  (this id read write : Nat → UInt64)
/-- these numbers stand where the base has written them -/
structure Home [F : Firm] (m : Mem) : Prop where
  add : ld8 m (Code.V + 16) = F.add
  gate : ld8 m (Code.V + 32) = F.gate
  many : ld8 m (Code.V + 136) = UInt64.ofNat F.disks
  few : F.disks ≤ 600
  dev : ∀ (i : Nat), i < F.disks → (ld8 m (Code.DEV + 64 * i) = F.this i) ∧ (ld8 m (Code.DEV + 64 * i + 8) = F.id i) ∧ (ld8 m (Code.DEV + 64 * i + 16) = F.read i) ∧ (ld8 m (Code.DEV + 64 * i + 24) = F.write i)
/-- a function of disk `i` is called with block `q`, 512 bytes, and the base's own buffer (UEFI 2.10, 13.9: This, MediaId, LBA, BufferSize, Buffer) -/
def Calls [F : Firm] (i : Nat) (q : UInt64) (c : Cpu) : Prop := (i < F.disks) ∧ (c.reg 1 = F.this i) ∧ (c.reg 2 = F.id i) ∧ (c.reg 8 = q) ∧ (c.reg 9 = 512) ∧ (c.reg 10 = UInt64.ofNat Code.BUF + F.add)
/-- **what the firmware does then**: it reads: no disk changes, and nothing of our memory but the buffer; if it says 0, there lies the block; if not, anything -/
structure Reply [F : Firm] (d : Disks) (c : Cpu) (d' : Disks) (c' : Cpu) : Prop where
  read : ∀ (i : Nat) (q : UInt64), Calls i q c → c.reg 0 = F.read i → (d' = d) ∧ (∀ (a : Nat), (a < Code.BUF ∨ Code.BUF + 512 ≤ a) → c'.mem a = c.mem a) ∧ (c'.reg 0 = 0 → ∀ (j : Nat), j < 512 → c'.mem (Code.BUF + j) = (d i q.toNat).getD j 0)
/-- code, and calls of the firmware; only calls of which `Reply` says something -/
inductive Flows [P : Progs] [F : Firm] (T : Disks → List Ins → Cpu → Prop) : Disks → List Ins → Cpu → Prop
  | now {d l c} : T d l c → Flows T d l c
  | code {U : List Ins → Cpu → Prop} {d l c} : Leads U l c → (∀ (l : List Ins) (c : Cpu), U l c → Flows T d l c) → Flows T d l c
  | call {d l c n} (i : Nat) (q : UInt64) : c.reg 14 = F.gate → c.reg 15 = place n → isPlace n → Calls i q c → c.reg 0 = F.read i → (∀ (d' : Disks) (c' : Cpu), Reply d c d' c' → Flows T d' (behind n) c') → Flows T d (.jr 14 :: l) c
variable [P : Progs] [F : Firm]
theorem num_DEV : Code.DEV = 2159149056 := rfl
def loadCode : List Ins := [.st 11 184 9, .num 0 0, .num 3 Code.BUF, .num 9 (Code.BUF + 512), .lab 230]
def code230 : List Ins := [.st 3 0 0, .lea 3 3 8, .cmp 3 9, .jcc below 230]
def callCode : List Ins := List.flatten [Code.device, [.ld 0 3 16, .adr 15 207, .ld 14 11 32]]
def code207 : List Ins := List.flatten [Code.vars, [.st 11 192 0, .cmpi 0 0, .jcc equal 231, .ld 9 11 184, .cmpi 9 4, .jcc equal Code.dead, .num 0 0, .num 3 Code.BUF, .num 2 (Code.BUF + 512), .lab 266]]
def code266 : List Ins := [.st 3 0 0, .st 3 8 0, .st 3 16 0, .st 3 24 0, .lea 3 3 32, .cmp 3 2, .jcc below 266]
def code231 : List Ins := [.num 12 Code.BUF, .num 13 (Code.W + 0x1320000), .num 14 512, .adr 10 232, .jmp Code.move]
def code232 : List Ins := List.flatten [Code.vars, [.ld 9 11 184, .cmpi 9 4, .jcc equal Code.loop, .ld 0 11 192, .cmpi 0 0, .jcc unequal Code.sad, .jmp Code.glad]]
def code233 : List Ins := [.num 3 (Code.W + 0x1200018), .st 3 0 0, .jmp Code.loop]
theorem at_load : behind Code.load = loadCode ++ behind 230 := by decide +kernel
theorem at_230 : behind 230 = code230 ++ (callCode ++ (.jr 14 :: (.lab 207 :: behind 207))) := by decide +kernel
theorem at_207 : behind 207 = code207 ++ behind 266 := by decide +kernel
theorem at_266 : behind 266 = code266 ++ (.lab 231 :: behind 231) := by decide +kernel
theorem at_231 : behind 231 = code231 ++ (behind 231).drop code231.length := by decide +kernel
theorem at_232 : behind 232 = code232 ++ (behind 232).drop code232.length := by decide +kernel
theorem at_sad : behind Code.sad = [.num 0 2, .jmp 233] ++ (behind Code.sad).drop 2 := by decide +kernel
theorem at_glad : behind Code.glad = [.num 0 0, .lab 233] ++ behind 233 := by decide +kernel
theorem at_233 : behind 233 = code233 ++ (behind 233).drop code233.length := by decide +kernel
variable {T : List Ins → Cpu → Prop}
/-- the buffer is overwritten before each read -/
theorem wipe_ok {n x : Nat} {c : Cpu} (h3 : (c.reg 3).toNat = x) (h9 : (c.reg 9).toNat = x + 8 * (n + 1)) (lo : Code.REC ≤ x) (hi : x + 8 * (n + 1) ≤ LIMIT)
    (q : ∀ (c' : Cpu), (∀ (i : Nat), i ≠ 3 → c'.reg i = c.reg i) → (∀ (a : Nat), (a < x ∨ x + 8 * (n + 1) ≤ a) → c'.mem a = c.mem a) → Leads T (callCode ++ (.jr 14 :: (.lab 207 :: behind 207))) c') : Leads T (behind 230) c := by
  induction n generalizing x c with
  | zero =>
    rw [at_230]; apply does; unfold code230; nums at lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : ¬ c.reg 3 + 8 < c.reg 9 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    walk [h3, g]
    exact ⟨fun _ _ => q _ (fun i hi => by simp [hi]) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)), by omega⟩
  | succ n ih =>
    rw [at_230]; apply does; unfold code230; nums at lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : c.reg 3 + 8 < c.reg 9 := UInt64.lt_iff_toNat_lt.2 (by omega)
    walk [h3, g]
    refine ⟨fun _ _ => ⟨by decide +kernel, ih (x := x + 8) (by exact p) (by show (c.reg 9).toNat = _; omega) (by nums; omega) (by nums; omega) fun c' r m => q c' (fun i hi => (r i hi).trans (by simp [hi])) (fun a ha => (m a (by omega)).trans (write_off _ _ _ _ (by rw [word_len]; omega)))⟩, by omega⟩
/-- 32 bytes at a time become 0 -/
theorem zero32 (m : Mem) (x : Nat) : ∀ (a : Nat), write (write (write (write m x (word 0)) (x + 8) (word 0)) (x + 16) (word 0)) (x + 24) (word 0) a = if x ≤ a ∧ a < x + 32 then 0 else m a := by
  intro a; have w : word 0 = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have z : ∀ (i : Nat), ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).getD i 0 = 0 := fun i => by
    rcases Nat.lt_or_ge i 8 with h | h
    · have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl
  unfold write; rw [w]; simp only [z, List.length_cons, List.length_nil]; repeat' split
  all_goals first | rfl | omega
theorem fill32 {n x : Nat} {c : Cpu} (h0 : c.reg 0 = 0) (h3 : (c.reg 3).toNat = x) (h2 : (c.reg 2).toNat = x + 32 * (n + 1)) (lo : Code.REC ≤ x) (hi : x + 32 * (n + 1) ≤ LIMIT)
    (q : ∀ (c' : Cpu), (∀ (a : Nat), c'.mem a = if x ≤ a ∧ a < x + 32 * (n + 1) then 0 else c.mem a) → Leads T (.lab 231 :: behind 231) c') : Leads T (behind 266) c := by
  induction n generalizing x c with
  | zero =>
    rw [at_266]; apply does; unfold code266; nums at lo hi
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : ¬ c.reg 3 + 32 < c.reg 2 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    have m8 : (x + 8) % 18446744073709551616 = x + 8 := by omega
    have m16 : (x + 16) % 18446744073709551616 = x + 16 := by omega
    have m24 : (x + 24) % 18446744073709551616 = x + 24 := by omega
    walk [h0, h3, g, m8, m16, m24]
    refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => q _ fun a => ?_, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    exact zero32 c.mem x a
  | succ n ih =>
    rw [at_266]; apply does; unfold code266; nums at lo hi
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : c.reg 3 + 32 < c.reg 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
    have m8 : (x + 8) % 18446744073709551616 = x + 8 := by omega
    have m16 : (x + 16) % 18446744073709551616 = x + 16 := by omega
    have m24 : (x + 24) % 18446744073709551616 = x + 24 := by omega
    walk [h0, h3, g, m8, m16, m24]
    refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨by decide +kernel, ih (x := x + 32) (by exact h0) (by exact p) (by show (c.reg 2).toNat = _; omega) (by nums; omega) (by nums; omega) fun c' m => q c' fun a => ?_⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    rw [m a]; dsimp only; rw [zero32 c.mem x a]; repeat' split
    all_goals first | rfl | omega
/-- cell 3: what the disk said -/
theorem tell_ok {c : Cpu} (q : ∀ (c' : Cpu), c'.mem = write c.mem (Code.W + 0x1200018) (word (c.reg 0)) → Leads T (behind Code.loop) c') : Leads T (behind 233) c := by
  rw [at_233]; apply does; unfold code233; walk []; exact ⟨by decide +kernel, q _ rfl⟩
/-- from the return of the firmware on: `k`, the kind of the record, stands in number 23 of the base -/
theorem after_read {c : Cpu} (dead : ∀ (c : Cpu), Leads T (behind Code.dead) c) (h : ld8 c.mem (Code.V + 184) = 4 ∨ ld8 c.mem (Code.V + 184) = 15)
    (q : ∀ (c' : Cpu), (ld8 c.mem (Code.V + 184) = 4 → c.reg 0 = 0) → (∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 192) ∨ (Code.V + 200 ≤ a ∧ a < Code.W + 0x1200018) ∨ (Code.W + 0x1200020 ≤ a ∧ a < Code.W + 0x1320000) ∨ Code.W + 0x1320200 ≤ a) → c'.mem a = c.mem a) →
      (∀ (j : Nat), j < 512 → c'.mem (Code.W + 0x1320000 + j) = if c.reg 0 = 0 then c.mem (Code.BUF + j) else 0) →
      (∀ (j : Nat), j < 8 → c'.mem (Code.W + 0x1200018 + j) = if ld8 c.mem (Code.V + 184) = 4 then c.mem (Code.W + 0x1200018 + j) else (word (if c.reg 0 = 0 then 0 else 2)).getD j 0) → Leads T (behind Code.loop) c') : Leads T (behind 207) c := by
  -- the block goes to the memory of `sys`, then the answer to its cell
  have go : ∀ (c1 : Cpu), (ld8 c.mem (Code.V + 184) = 4 → c.reg 0 = 0) → (∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 192) ∨ Code.V + 200 ≤ a) → c1.mem a = c.mem a) → ld8 c1.mem (Code.V + 192) = c.reg 0 →
      (∀ (j : Nat), j < 512 → c1.mem (Code.BUF + j) = if c.reg 0 = 0 then c.mem (Code.BUF + j) else 0) → Leads T (behind 231) c1 := by
    intro c1 k4 m1 a1 b1
    rw [at_231]; apply does; unfold code231; walk []
    refine ⟨by decide +kernel, move_ok (L := 232) 512 Code.BUF (Code.W + 0x1320000) rfl (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun c2 _ m2 => ?_⟩
    dsimp only at m2; have l2 := slice_len c1.mem Code.BUF 512
    have o2 : ∀ (a : Nat), (a < Code.W + 0x1320000 ∨ Code.W + 0x1320200 ≤ a) → c2.mem a = c1.mem a := fun a ha => by rw [m2]; exact write_off _ _ _ _ (by rw [l2]; omega)
    have i2 : ∀ (j : Nat), j < 512 → c2.mem (Code.W + 0x1320000 + j) = if c.reg 0 = 0 then c.mem (Code.BUF + j) else 0 := fun j hj => by rw [m2, write_in _ _ _ _ (by rw [l2]; exact hj), slice_get _ _ _ _ hj]; exact b1 j hj
    have k2 : ld8 c2.mem 2159018168 = ld8 c.mem (Code.V + 184) := ld_congr fun a h1 h2 => (o2 a (by nums; omega)).trans (m1 a (by nums at h1 h2 ⊢; omega))
    have r2 : ld8 c2.mem 2159018176 = c.reg 0 := by rw [← a1]; exact ld_congr fun a h1 h2 => o2 a (by nums at h1 h2 ⊢; omega)
    rw [at_232]; apply does; unfold code232
    have fin : ∀ (c3 : Cpu) (v : UInt64), ld8 c.mem (Code.V + 184) ≠ 4 → c3.mem = c2.mem → c3.reg 0 = v → v = (if c.reg 0 = 0 then 0 else 2) → Leads T (behind 233) c3 := by
      intro c3 v n4 m3 r0 hv; refine tell_ok fun c4 m4 => ?_
      rw [m3, r0, hv] at m4; have wl := word_len (if c.reg 0 = 0 then 0 else 2)
      refine q c4 k4 (fun a ha => ?_) (fun j hj => ?_) (fun j hj => ?_)
      · nums at ha; rw [m4, write_off _ _ _ _ (by rw [wl]; nums; omega), o2 a (by nums; omega)]; exact m1 a (by nums; omega)
      · rw [m4, write_off _ _ _ _ (by rw [wl]; omega)]; exact i2 j hj
      · rw [m4, write_in _ _ _ _ (by rw [wl]; exact hj), if_neg n4]
    rcases h with h | h
    · have h9 : ld8 c.mem 2159018168 = 4 := h
      walk [k2, h9]; refine ⟨by decide +kernel, q _ k4 (fun a ha => ?_) i2 (fun j hj => ?_)⟩
      · nums at ha; exact (o2 a (by nums; omega)).trans (m1 a (by nums; omega))
      · rw [if_pos h]; exact (o2 _ (by omega)).trans (m1 _ (by nums; omega))
    · have h9 : ld8 c.mem 2159018168 = 15 := h
      have n4 : ld8 c.mem (Code.V + 184) ≠ 4 := by rw [h]; decide
      by_cases z : c.reg 0 = 0
      · walk [k2, h9, r2, z]; refine ⟨by decide +kernel, ?_⟩
        rw [at_glad]; apply does; walk []; exact fin _ 0 n4 rfl rfl (by rw [if_pos z])
      · walk [k2, h9, r2, z]; refine ⟨by decide +kernel, ?_⟩
        rw [at_sad]; apply does; walk []; exact ⟨by decide +kernel, fin _ 2 n4 rfl rfl (by rw [if_neg z])⟩
  have h' : ld8 (write c.mem 2159018176 (word (c.reg 0))) 2159018168 = ld8 c.mem (Code.V + 184) := ld_other' _ _ _ _ (by omega)
  rw [at_207]; apply does; unfold code207
  by_cases z : c.reg 0 = 0
  · walk [z]; refine ⟨by decide +kernel, go _ (fun _ => z) (fun a ha => write_off _ _ _ _ (by rw [word_len]; nums at ha; omega)) (by rw [z]; exact ld_same _ _ _) (fun j hj => ?_)⟩
    rw [if_pos z]; exact write_off _ _ _ _ (by rw [word_len]; nums; omega)
  · have fours : ld8 c.mem (Code.V + 184) ≠ 4 → Leads T (behind 266) ⟨fun i => if i = 2 then 2157969920 else if i = 3 then 2157969408 else if i = 0 then 0 else if i = 9 then ld8 c.mem 2159018168 else if i = 11 then 2159017984 else c.reg i, none, write c.mem 2159018176 (word (c.reg 0))⟩ := fun n4 =>
      fill32 (n := 15) (x := Code.BUF) rfl rfl rfl (by decide) (by decide) fun c1 m1 => .through (l := [.lab 231]) rfl (go _ (fun h => absurd h n4) (fun a ha => ?_) ?_ (fun j hj => ?_))
    · rcases h with h | h
      · have h9 : ld8 c.mem 2159018168 = 4 := h
        walk [z, h', h9]; exact ⟨by decide +kernel, dead _⟩
      · have h9 : ld8 c.mem 2159018168 = 15 := h
        have f := fours (by rw [h]; decide)
        rw [h9] at f; walk [z, h', h9]; exact f
    · rw [m1 a, if_neg (by nums; nums at ha; omega)]; exact write_off _ _ _ _ (by rw [word_len]; nums at ha; omega)
    · rw [show c.reg 0 = ld8 (write c.mem 2159018176 (word (c.reg 0))) 2159018176 from (ld_same _ _ _).symm]
      exact ld_congr fun a h1 h2 => by rw [m1 a, if_neg (by nums at h1 h2 ⊢; omega)]
    · rw [if_neg z, m1, if_pos (by omega)]
/-- what a record that asks the disk may change in the base: its buffer, and the numbers 23 and 24 -/
def Spared (a : Nat) : Prop := (a < Code.BUF) ∨ (Code.V ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 200 ≤ a ∧ a < Code.W)
theorem Home.keep {m m' : Mem} (h : Home m) (e : ∀ (a : Nat), ((Code.V + 16 ≤ a ∧ a < Code.V + 184) ∨ (Code.DEV ≤ a ∧ a < Code.DEV + 38400)) → m' a = m a) : Home m' := by
  have f := h.few
  have w : ∀ (a : Nat), (Code.V + 16 ≤ a ∧ a + 8 ≤ Code.V + 184 ∨ Code.DEV ≤ a ∧ a + 8 ≤ Code.DEV + 38400) → ld8 m' a = ld8 m a := fun a ha => ld_congr fun i h1 h2 => e i (by omega)
  refine ⟨by rw [w _ (by omega)]; exact h.add, by rw [w _ (by omega)]; exact h.gate, by rw [w _ (by omega)]; exact h.many, f, fun i hi => ?_⟩
  rw [w _ (by omega), w _ (by omega), w _ (by omega), w _ (by omega)]; exact h.dev i hi
theorem At.spared {r p c c'} (h : At r p c) (e : ∀ (a : Nat), Spared a → c'.mem a = c.mem a) : At r p c' := by
  obtain ⟨p1, p2, lo, hi, R, tb⟩ := h; unfold Spared at e; nums at p1 p2 lo hi e
  exact ⟨by rw [← p1]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega), by rw [← p2]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega), lo, hi, by rw [← R]; simp only [R]; refine (slice_congr fun i h1 h2 => e i (by omega)).trans R, fun k hk => by rw [← tb k hk]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega)⟩
/-- what is to show for one record that asks the disk: the machine stops, or it is at the head of the loop again, with the rest of the records, and `Obey` holds, for the disks, too -/
def Asked (r : List UInt8) (p : Nat) (m : Mem) (d : Disks) (d' : Disks) (l : List Ins) (c : Cpu) : Prop := (l = behind Code.stop) ∨ (l = behind Code.dead) ∨
  ((l = behind Code.loop) ∧ (At (r.drop 16) (p + 16) c) ∧ (Home c.mem) ∧ (∀ (x : List UInt8), Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view m, d, x⟩ ⟨view c.mem, d', x⟩))
theorem lba {b n : UInt64} (hb : b.toNat < 4294967296) (hn : n.toNat < 4294967296) : (n <<< 32 ||| b).toNat = b.toNat + 4294967296 * n.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, show n.toNat * 2 ^ 32 = 2 ^ 32 * n.toNat by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
/-- **the records 4 and 15** -/
theorem load_ok {r p m d c} (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 4 ∨ nat4 r 12 = 15) : Flows (Asked r p m d) d (behind Code.load) c := by
  obtain ⟨A, M, O, a, b, n, k9, nx, ba, _⟩ := h
  replace ba : c.reg 11 = 2159017984 := ba
  have la := nat4_lt r 0; have lb := nat4_lt r 4; have ln := nat4_lt r 8
  -- up to the call
  let q : UInt64 := c.reg 2 <<< 32 ||| c.reg 1
  let U : List Ins → Cpu → Prop := fun l c1 => (l = behind Code.stop) ∨ ((l = .jr 14 :: (.lab 207 :: behind 207)) ∧ (c1.reg 14 = F.gate) ∧ (c1.reg 15 = place 207) ∧ (Calls (nat4 r 0) q c1) ∧ (c1.reg 0 = F.read (nat4 r 0)) ∧
    (∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 184) ∨ Code.V + 192 ≤ a) → c1.mem a = c.mem a) ∧ (ld8 c1.mem (Code.V + 184) = c.reg 9))
  refine .code (U := U) ?_ ?_
  · rw [at_load]; apply does; unfold loadCode; walk [ba]
    refine wipe_ok (n := 63) (x := Code.BUF) rfl rfl (by decide) (by decide) fun c1 r1 m1 => ?_
    have m1' : ∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 184) ∨ Code.V + 192 ≤ a) → c1.mem a = c.mem a := fun a ha => by nums at ha; rw [m1 a (by nums; omega)]; exact write_off _ _ _ _ (by rw [word_len]; omega)
    have H1 : Home c1.mem := H.keep fun a ha => m1' a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
    have k1 : ld8 c1.mem (Code.V + 184) = c.reg 9 := by
      rw [show c.reg 9 = ld8 (write c.mem 2159018168 (word (c.reg 9))) 2159018168 from (ld_same _ _ _).symm]; exact ld_congr fun a h1 h2 => m1 a (by nums at h1 h2 ⊢; omega)
    have g11 : c1.reg 11 = 2159017984 := (r1 11 (by decide)).trans (by simp [ba])
    have g8 : c1.reg 8 = c.reg 8 := (r1 8 (by decide)).trans (by simp)
    have g2 : c1.reg 2 = c.reg 2 := (r1 2 (by decide)).trans (by simp)
    have g1 : c1.reg 1 = c.reg 1 := (r1 1 (by decide)).trans (by simp)
    have many := H1.many; have ad := H1.add; have gt := H1.gate; have few := H1.few; nums at many ad gt
    apply does; unfold callCode Code.device Code.real; simp only [num_DEV]
    have cm : (UInt64.ofNat F.disks ≤ c.reg 8) = (F.disks ≤ nat4 r 0) := by rw [UInt64.le_iff_toNat_le, a]; simp; omega
    by_cases lt : F.disks ≤ nat4 r 0
    · walk [g11, g8, many, cm, lt]; exact ⟨by decide +kernel, .now (.inl rfl)⟩
    obtain ⟨d1, d2, d3, d4⟩ := H1.dev (nat4 r 0) (by omega); rw [num_DEV] at d1 d2 d3 d4
    have e8 : ((2159149056 : UInt64) + c.reg 8 <<< 6).toNat = 2159149056 + 64 * nat4 r 0 := by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
    generalize hz : (2159149056 : UInt64) + c.reg 8 <<< 6 = z at e8
    have m8 : (2159149056 + 64 * nat4 r 0 + 8) % 18446744073709551616 = 2159149056 + 64 * nat4 r 0 + 8 := by omega
    have m16 : (2159149056 + 64 * nat4 r 0 + 16) % 18446744073709551616 = 2159149056 + 64 * nat4 r 0 + 16 := by omega
    walk [g11, g8, g2, g1, many, cm, lt, hz, e8, m8, m16, d1, d2, d3, ad, gt]
    exact ⟨fun _ => ⟨fun _ => ⟨fun _ => .now (.inr ⟨rfl, rfl, rfl, ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩, rfl, m1', k1⟩), by omega⟩, by omega⟩, by omega⟩
  · intro l c1 u; rcases u with u | ⟨u, g14, g15, cl, g0, m1, k1⟩
    · exact .now (.inl u)
    subst u; refine .call (nat4 r 0) q g14 g15 (by decide +kernel) cl g0 fun d' c2 R => ?_
    obtain ⟨rfl, m2, ok⟩ := R.read _ _ cl g0
    have k2 : ld8 c2.mem (Code.V + 184) = c.reg 9 := by rw [← k1]; exact ld_congr fun a h1 h2 => m2 a (by nums at h1 h2 ⊢; omega)
    have k4 : (c.reg 9 = 4) = (nat4 r 12 = 4) := propext ⟨fun e => by rw [← k9, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [k9, e]; rfl)⟩
    have k15 : nat4 r 12 = 15 → c.reg 9 = 15 := fun e => UInt64.toNat_inj.1 (by rw [k9, e]; rfl)
    refine .code (U := Asked r p m d' d') (after_read (fun _ => .now (.inr (.inl rfl))) ?_ fun c3 a3 m3 b3 w3 => ?_) fun _ _ h => .now h
    · rw [k2]; exact k.imp (fun e => k4.mpr e) k15
    have fr : ∀ (a : Nat), (a < Code.BUF ∨ (Code.V ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 200 ≤ a ∧ a < Code.W + 0x1200018) ∨ (Code.W + 0x1200020 ≤ a ∧ a < Code.W + 0x1320000) ∨ Code.W + 0x1320200 ≤ a) → c3.mem a = c.mem a := fun a ha => by
      nums at ha; rw [m3 a (by nums; omega), m2 a (by nums; omega), m1 a (by nums; omega)]
    have sp : ∀ (a : Nat), Spared a → c3.mem a = c.mem a := fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega)
    have qn : q.toNat = nat4 r 4 + 4294967296 * nat4 r 8 := by rw [lba (by rw [b]; exact lb) (by rw [n]; exact ln), b, n]
    refine .now (.inr (.inr ⟨rfl, A.spared sp, H.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega), fun x => ?_⟩)); simp only [k2, k4] at a3 w3
    have good : c2.reg 0 = 0 → ∀ (j : Nat), j < 512 → view c3.mem (Sys.BLK + j) = (d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).getD j 0 := fun z j hj => by
      show c3.mem (Code.W + (0x1320000 + j)) = _; rw [← Nat.add_assoc, b3 j hj, if_pos z, ok z j hj, qn]
    rcases k with k | k
    · refine .inr (.inr (.inr (.inr (.inl ⟨k, rfl, rfl, fun i hi => ?_, good (a3 k)⟩))))
      show c3.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.BLK at hi
      by_cases z : 0x1200018 ≤ i ∧ i < 0x1200020
      · have w := w3 (i - 0x1200018) (by omega); rw [if_pos k, show Code.W + 0x1200018 + (i - 0x1200018) = Code.W + i by omega] at w; rw [w, m2 _ (by nums; omega), m1 _ (by nums; omega)]; rfl
      · exact fr _ (by nums; omega)
    · have n4 : ¬ nat4 r 12 = 4 := by omega
      have cell : ∀ (v : Nat), v < 18446744073709551616 → (if c2.reg 0 = 0 then (0 : UInt64) else 2) = UInt64.ofNat v → Sys.n8 (view c3.mem) (Sys.CEL + 24) = v := fun v hv e => Sys.n8_poke (fun j hj => by
        show c3.mem (Code.W + (0x1200018 + j)) = _; rw [← Nat.add_assoc, w3 j hj, if_neg n4, e]; exact word_byte _ _ hv hj) hv
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, rfl, rfl, fun i h1 h2 => ?_, ?_⟩))))))))))
      · show c3.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.BLK at h1; unfold Sys.CEL at h2; exact fr _ (by nums; omega)
      · by_cases z : c2.reg 0 = 0
        · exact .inl ⟨cell 0 (by decide) (by rw [if_pos z]; rfl), good z⟩
        · refine .inr ⟨cell 2 (by decide) (by rw [if_neg z]; rfl), fun j hj => ?_⟩
          show c3.mem (Code.W + (0x1320000 + j)) = _; rw [← Nat.add_assoc, b3 j hj, if_neg z]
/-- **from the head of the loop on**: a record of kind 4 or 15 does what `Obey` says, or the machine stops -/
theorem does_load {r p d c} (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 4 ∨ nat4 r 12 = 15) : Flows (Asked r p c.mem d) d (behind Code.loop) c := by
  refine .code (U := fun l c1 => (l = behind Code.stop) ∨ ((l = behind Code.load) ∧ (Got r p c.mem c1))) ?_ ?_
  · refine reads h (fun _ _ => .now (.inl rfl)) fun c1 lr g => ?_
    have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
    have same : ∀ (z : Option (UInt64 × UInt64)), Got r p c.mem { c1 with cmp := z } := fun z => ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩
    rcases k with k | k
    · exact picks 4 Code.load (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z⟩)
    · exact picks 15 Code.load (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z⟩)
  · intro l c1 u; rcases u with u | ⟨u, g⟩
    · exact .now (.inl u)
    · subst u; exact load_ok g (H.keep fun a ha => g.keep a (by nums at ha ⊢; rw [num_DEV] at ha; omega)) k
end Sand
