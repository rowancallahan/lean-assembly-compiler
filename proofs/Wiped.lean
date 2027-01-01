-- SPDX-License-Identifier: GPL-2.0-only
import Rings
/-! # The records 13 and 16: a piece of memory goes to BOSS; what a command has left in the base is wiped -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [F : Firm] [S : Scope] [Z : Hist]
/-! ## 13 -/
def bossCode : List Ins := List.flatten [Code.inside 8 2, [.cmpi 1 0x20000, .jcc atLeast Code.stop, .num 0 Code.W, .add 8 0, .ld 0 11 16, .add 8 0, .mov 0 8, .mov 8 2, .mov 2 0, .ld 0 11 112, .add 1 0, .ld 0 11 48, .adr 15 216, .ld 14 11 32]]
def code216 : List Ins := List.flatten [Code.vars, [.jmp Code.loop]]
theorem at_boss : behind Code.boss = bossCode ++ (.jr 14 :: (.lab 216 :: behind 216)) := by decide +kernel
theorem at_216 : behind 216 = code216 ++ (behind 216).drop code216.length := by decide +kernel
variable {r : List UInt8} {p : Nat} {m : Mem} {d : Disks} {c : Cpu}
/-- **record 13**, for the place of the segments and gates: `sys` names no other (`r13_a` in proofs/Kept.lean). The base itself looks only whether the place begins in the first 128 KiB of BOSS -/
theorem boss_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 13) (lo : 0x8000 ≤ nat4 r 4) (hi : nat4 r 4 + nat4 r 8 ≤ 0xA000) : Flow (Asked r p m d) d (behind Code.boss) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have gt := H.gate; have bo := H.boss; have ad := H.add; have cp := H.copy; nums at gt bo ad cp; have a := h.a; have b := h.b; have n := h.n
  have la := nat4_lt r 0
  have s1 : (c.reg 8 + c.reg 2).toNat = nat4 r 0 + nat4 r 8 := by rw [UInt64.toNat_add, a, n]; omega
  have l2 : ¬ (131072 : UInt64) ≤ c.reg 1 := fun g => by have := UInt64.le_iff_toNat_le.1 g; rw [b] at this; simp only [UInt64.reduceToNat] at this; omega
  refine .code (U := fun l c2 => ((l = behind Code.stop) ∧ (c2.mem = c.mem) ∧ (Code.SIZE < nat4 r 0 + nat4 r 8)) ∨ ((l = .jr 14 :: (.lab 216 :: behind 216)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 216) ∧ (c2.reg 0 = F.copy) ∧ (c2.reg 1 = F.boss + UInt64.ofNat (nat4 r 4)) ∧ (c2.reg 2 = UInt64.ofNat (Code.W + nat4 r 0) + F.add) ∧ (c2.reg 8 = UInt64.ofNat (nat4 r 8)) ∧ (nat4 r 0 + nat4 r 8 ≤ 0x12000000) ∧ (c2.mem = c.mem))) ?_ ?_
  · rw [at_boss]; apply does; unfold bossCode
    rcases Classical.em (301989889 ≤ c.reg 8 + c.reg 2) with lt | lt
    · have no := UInt64.le_iff_toNat_le.1 lt; rw [s1] at no; simp only [UInt64.reduceToNat] at no
      walk [ba, lt]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, rfl, by omega⟩)⟩
    · have le : nat4 r 0 + nat4 r 8 ≤ 0x12000000 := by have := mt UInt64.le_iff_toNat_le.2 lt; rw [s1] at this; simp only [UInt64.reduceToNat] at this; omega
      walk [ba, lt, l2, gt, bo, ad, cp]
      have o : ∀ (x : UInt64) (k : Nat), x.toNat = k → x = UInt64.ofNat k := fun x k e => by rw [← e]; exact (UInt64.ofNat_toNat).symm
      exact .now (.inr ⟨rfl, rfl, rfl, rfl, by dsimp only; rw [o _ _ b]; exact UInt64.add_comm _ _, by dsimp only; rw [o _ _ a, UInt64.add_comm (UInt64.ofNat (nat4 r 0)) 2382364672]; rfl, o _ _ n, le, rfl⟩)
  · intro l c2 u; rcases u with ⟨u, e, no⟩ | ⟨rfl, g14, g15, g0, g1, g2, g8, le, m2⟩
    · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, .inr (.inr (.inl ⟨k, no⟩))⟩)
    refine .call g14 g15 (by decide +kernel) (.give _ _ _ g0 g1 g2 g8 le lo hi) (puts_no g15 (by decide +kernel)) fun _ _ d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.give _ _ _ g0 g1 g2 g8 le lo hi; have m3 := m3 (not_flushing g15 (by decide +kernel)); rw [m2] at m3
    refine .code (U := Asked r p m d' d') ?_ fun _ _ h => .now h
    rw [at_216]; apply does; unfold code216; walk []
    have fr : ∀ (a : Nat), (a < Code.W + Sys.BOS + nat4 r 4 ∨ Code.W + Sys.BOS + nat4 r 4 + nat4 r 8 ≤ a) → c3.mem a = c.mem a := fun a ha => by rw [m3]; exact write_off _ _ _ _ (by rw [slice_len]; omega)
    have bs : Sys.BOS = 536870912 := rfl
    refine ⟨by decide +kernel, .now (.inr (.inr ⟨rfl, h.at'.spared fun a ha => fr a (.inl ?_), H.keep fun a ha => fr a (.inl ?_), fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩)))))))), fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩))⟩
    · unfold Spared at ha; nums at ha ⊢; omega
    · nums at ha ⊢; rw [num_DEV] at ha; omega
    · show c3.mem (Code.W + i) = view m i; rw [← h.mem]; exact fr _ (by omega)
    · show c3.mem (Code.W + (Sys.BOS + nat4 r 4 + i)) = view m (nat4 r 0 + i); rw [← h.mem, m3, show Code.W + (Sys.BOS + nat4 r 4 + i) = Code.W + Sys.BOS + nat4 r 4 + i by omega, write_in _ _ _ _ (by rw [slice_len]; exact hi), slice_get _ _ _ _ hi, Nat.add_assoc]; rfl
/-! ## 16 -/
def wipeCode : List Ins := [.num 0 0, .st 11 8 0, .st 11 96 0, .st 11 104 0, .st 11 184 0, .st 11 192 0, .st 11 200 0, .st 11 208 0, .num 3 (Code.V + Code.X), .num 2 (Code.V + Code.X + 1536), .lab 226]
def nullCode (l : Nat) : List Ins := [.st 3 0 0, .st 3 8 0, .st 3 16 0, .st 3 24 0, .lea 3 3 32, .cmp 3 2, .jcc below l]
theorem at_WORK : Code.WORK = 2164260864 := rfl
theorem at_TOP : Code.TOP = 2382364672 := rfl
theorem at_wipe : behind Code.wipe = wipeCode ++ behind 226 := by decide +kernel
theorem at_226 : behind 226 = nullCode 226 ++ ([.num 3 Code.BUF, .num 2 (Code.BUF + 512), .lab 227] ++ behind 227) := by decide +kernel
theorem at_227 : behind 227 = nullCode 227 ++ ([.num 3 Code.WORK, .num 2 Code.TOP, .lab 228] ++ behind 228) := by decide +kernel
theorem at_228 : behind 228 = nullCode 228 ++ ([.ld 3 11 216, .num 2 (Code.REC + 0x200000), .lab 229] ++ behind 229) := by decide +kernel
theorem at_229 : behind 229 = nullCode 229 ++ ([.ld 3 11 112, .lea 3 3 0xA000, .lea 2 3 0x17000, .lab 265] ++ behind 265) := by decide +kernel
theorem at_265 : behind 265 = [.st 3 0 0, .st 3 8 0, .st 3 16 0, .st 3 24 0] ++ ([.lea 3 3 32, .cmp 3 2, .jcc below 265] ++ ([.jmp Code.loop] ++ (behind 265).drop 8)) := by decide +kernel
/-- zeros from `x` on, 32 bytes at a time, up to `e` and at most 31 bytes behind it; registers 0, 2 and 11 stay -/
theorem null_ok {T : List Ins → Cpu → Prop} {L : Nat} {rest : List Ins} (at' : behind L = nullCode L ++ rest) (pl : isPlace L) {e : Nat} : ∀ {n x : Nat} {c : Cpu}, c.reg 0 = 0 → (c.reg 3).toNat = x → (c.reg 2).toNat = e → (n = 0 ∨ x + 32 * n < e) → e ≤ x + 32 * (n + 1) → Code.REC ≤ x → x + 32 * (n + 1) ≤ LIMIT →
    (∀ (c' : Cpu), c'.reg 0 = 0 → c'.reg 11 = c.reg 11 → (∀ (a : Nat), c'.mem a = if x ≤ a ∧ a < x + 32 * (n + 1) then 0 else c.mem a) → Leads T rest c') → Leads T (behind L) c := by
  intro n; induction n with
  | zero =>
    intro x c h0 h3 h2 _ up lo hi q
    rw [at']; apply does; unfold nullCode; nums at lo hi
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : ¬ c.reg 3 + 32 < c.reg 2 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    have m8 : (x + 8) % 18446744073709551616 = x + 8 := by omega
    have m16 : (x + 16) % 18446744073709551616 = x + 16 := by omega
    have m24 : (x + 24) % 18446744073709551616 = x + 24 := by omega
    walk [h0, h3, g, m8, m16, m24]
    exact ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => q _ h0 rfl fun a => zero32 c.mem x a, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  | succ n ih =>
    intro x c h0 h3 h2 more up lo hi q
    rw [at']; apply does; unfold nullCode; nums at lo hi
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : c.reg 3 + 32 < c.reg 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
    have m8 : (x + 8) % 18446744073709551616 = x + 8 := by omega
    have m16 : (x + 16) % 18446744073709551616 = x + 16 := by omega
    have m24 : (x + 24) % 18446744073709551616 = x + 24 := by omega
    walk [h0, h3, g, m8, m16, m24]
    refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨pl, ih (x := x + 32) (by exact h0) (by exact p) (by exact h2) (by omega) (by omega) (by nums; omega) (by nums; omega) fun c' r0 r11 m => q c' r0 r11 fun a => ?_⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    rw [m a]; dsimp only; rw [zero32 c.mem x a]; repeat' split
    all_goals first | rfl | omega
/-- the same in BOSS: from 0xA000 to 0x21000 there -/
theorem far_ok {T : [Hist] → Disks → List Ins → Cpu → Prop} : ∀ {n x : Nat} {c : Cpu}, c.reg 0 = 0 → (c.reg 3).toNat = x → (c.reg 2).toNat = x + 32 * (n + 1) → F.boss.toNat + 0xA000 ≤ x → x + 32 * (n + 1) ≤ F.boss.toNat + 0x21000 →
    (∀ (c' : Cpu), c'.mem = c.mem → Flow T d ([.jmp Code.loop] ++ (behind 265).drop 8) c') → Flow T d (behind 265) c := by
  have low := F.low
  have steps : ∀ (n x : Nat) (c : Cpu), (c.reg 3).toNat = x → (c.reg 2).toNat = x + 32 * (n + 1) → F.boss.toNat + 0xA000 ≤ x → x + 32 * (n + 1) ≤ F.boss.toNat + 0x21000 →
      Flow T d ([.lea 3 3 32, .cmp 3 2, .jcc below 265] ++ ([.jmp Code.loop] ++ (behind 265).drop 8)) { c with cmp := none } → Flow T d (behind 265) c := by
    intro n x c h3 h2 lo hi q; rw [at_265]
    have ad : ∀ (k : Nat) (z : Option (UInt64 × UInt64)), k < 32 → Cpu.addr { c with cmp := z } 3 k = x + k := fun k z hk => by
      unfold Cpu.addr off; rw [if_pos (by omega)]; exact (add_nat h3 _ (by rw [UInt64.toNat_ofNat']; omega)).trans (by rw [UInt64.toNat_ofNat']; omega)
    refine .far ?_ ?_ (.far ?_ ?_ (.far ?_ ?_ (.far ?_ ?_ q)))
    all_goals first | (rw [show c = { c with cmp := c.cmp } from rfl, ad _ _ (by decide)]; omega) | (rw [ad _ _ (by decide)]; omega)
  intro n; induction n with
  | zero =>
    intro x c h0 h3 h2 lo hi q; refine steps 0 x c h3 h2 lo hi (.code (U := fun l c' => (l = [.jmp Code.loop] ++ (behind 265).drop 8) ∧ (c'.mem = c.mem)) ?_ ?_)
    · have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
      have g : ¬ c.reg 3 + 32 < c.reg 2 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
      apply does; walk [g]; exact .now ⟨rfl, rfl⟩
    · rintro l c' ⟨rfl, e⟩; exact q c' e
  | succ n ih =>
    intro x c h0 h3 h2 lo hi q
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    refine steps (n + 1) x c h3 h2 lo hi (.code (U := fun l c' => (l = behind 265) ∧ (c'.mem = c.mem) ∧ (c'.reg 0 = 0) ∧ ((c'.reg 3).toNat = x + 32) ∧ (c'.reg 2 = c.reg 2)) ?_ ?_)
    · have g : c.reg 3 + 32 < c.reg 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
      apply does; walk [g]; exact ⟨by decide +kernel, .now ⟨rfl, rfl, h0, p, rfl⟩⟩
    · rintro l c' ⟨rfl, e, r0, r3, r2⟩; exact ih r0 r3 (by rw [r2, h2]; omega) (by omega) (by omega) fun c'' e' => q c'' (e'.trans e)
/-- what record 16 leaves alone in the base: the records still to come, which end at `e`, the numbers for the whole time, the memory of `sys` -/
def Stays16 (e a : Nat) : Prop := (a < e) ∨ (Code.V ≤ a ∧ a < Code.V + 8) ∨ (Code.V + 16 ≤ a ∧ a < Code.V + 96) ∨ (Code.V + 112 ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 216 ≤ a ∧ a < Code.V + 12288) ∨ (Code.V + 13824 ≤ a ∧ a < Code.WORK) ∨ (Code.TOP ≤ a)
/-- what must be zero after it: the arguments of the last record, the key, the place for the firmware's answers, the block, the memory of nano's programs, and behind the last record -/
def Gone16 (e a : Nat) : Prop := (Code.V + 8 ≤ a ∧ a < Code.V + 16) ∨ (Code.V + 96 ≤ a ∧ a < Code.V + 112) ∨ (Code.V + 184 ≤ a ∧ a < Code.V + 216) ∨ (Code.V + 12288 ≤ a ∧ a < Code.V + 13824) ∨ (Code.BUF ≤ a ∧ a < Code.BUF + 512) ∨ (Code.WORK ≤ a ∧ a < Code.TOP) ∨ (e ≤ a ∧ a < Code.REC + 0x200000)
theorem word0 (w : Mem) (x a : Nat) : write w x (word 0) a = if x ≤ a ∧ a < x + 8 then 0 else w a := by
  by_cases h : x ≤ a ∧ a < x + 8
  · rw [if_pos h]; obtain ⟨i, rfl⟩ : ∃ i, a = x + i := ⟨a - x, by omega⟩
    rw [write_in _ _ _ _ (by rw [word_len]; omega)]; have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [if_neg h]; exact write_off _ _ _ _ (by rw [word_len]; omega)
set_option maxHeartbeats 800000 in
/-- **record 16**: the memory of `sys` and the disks stay; what a command has left in the base is zero -/
theorem wiped_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 16) : Flow (fun d' l c' => (Asked r p m d d' l c') ∧ (l = behind Code.loop → ∀ (a : Nat), Gone16 (p + 16 + (r.drop 16).length) a → c'.mem a = 0)) d (behind Code.wipe) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have A := h.at'; have st := A.stop; have hi := A.hi; have lo := A.lo; have bo := H.boss; have low := F.low
  generalize he : p + 16 + (r.drop 16).length = e at st hi ⊢
  nums at st bo hi lo
  have elo : 2155872256 ≤ e := by omega
  refine .code (U := fun l c5 => (l = behind 265) ∧ (c5.reg 0 = 0) ∧ (c5.reg 3 = F.boss + 0xA000) ∧ (c5.reg 2 = F.boss + 0xA000 + 0x17000) ∧ (∀ (a : Nat), Stays16 e a → c5.mem a = c.mem a) ∧ (∀ (a : Nat), Gone16 e a → c5.mem a = 0)) ?_ ?_
  · rw [at_wipe]; apply does; unfold wipeCode Code.X; walk [ba]
    refine null_ok at_226 (by decide +kernel) (e := 2159031808) (n := 47) (x := 2159030272) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) fun c1 r0 r11 m1 => ?_
    dsimp only at r11 m1; have r11 : c1.reg 11 = 2159017984 := r11.trans (by simp [ba])
    apply does; walk [r0]
    refine null_ok at_227 (by decide +kernel) (e := 2157969920) (n := 15) (x := 2157969408) r0 rfl rfl (by decide) (by decide) (by decide) (by decide) fun c2 r0 r11' m2 => ?_
    dsimp only at r11' m2; have r11 : c2.reg 11 = 2159017984 := r11'.trans (by simp [r11])
    apply does; rw [at_WORK, at_TOP]; walk [r0]
    refine null_ok at_228 (by decide +kernel) (e := 2382364672) (n := 6815743) (x := 2164260864) r0 rfl rfl (by decide) (by decide) (by decide) (by decide) fun c3 r0 r11' m3 => ?_
    dsimp only at r11' m3; have r11 : c3.reg 11 = 2159017984 := r11'.trans (by simp [r11])
    have s3 : ld8 c3.mem 2159018200 = UInt64.ofNat e := by
      rw [← st]; refine ld_congr fun a h1 h2 => ?_
      rw [m3, if_neg (by omega), m2, if_neg (by omega), m1, if_neg (by omega)]; simp only [word0]; repeat rw [if_neg (by omega)]
    have b3 : ld8 c3.mem 2159018096 = F.boss := by
      rw [← bo]; refine ld_congr fun a h1 h2 => ?_
      rw [m3, if_neg (by omega), m2, if_neg (by omega), m1, if_neg (by omega)]; simp only [word0]; repeat rw [if_neg (by omega)]
    apply does; walk [r0, r11, s3]
    refine null_ok at_229 (by decide +kernel) (e := 2157969408) (n := (2157969408 - e - 1) / 32) (x := e) r0 (by show (UInt64.ofNat e).toNat = e; rw [UInt64.toNat_ofNat']; omega) rfl (by omega) (by omega) (by nums; omega) (by nums; omega) fun c4 r0 r11' m4 => ?_
    dsimp only at r11' m4; have r11 : c4.reg 11 = 2159017984 := r11'.trans (by simp [r11])
    have b4 : ld8 c4.mem 2159018096 = F.boss := by rw [← b3]; exact ld_congr fun a h1 h2 => by rw [m4, if_neg (by omega)]
    apply does; walk [r0, r11, b4]
    refine .now ⟨rfl, r0, rfl, rfl, fun a ha => ?_, fun a ha => ?_⟩
    · unfold Stays16 at ha; rw [at_WORK, at_TOP] at ha; nums at ha
      rw [m4, if_neg (by omega), m3, if_neg (by omega), m2, if_neg (by omega), m1, if_neg (by omega)]; simp only [word0]; repeat rw [if_neg (by omega)]
    · unfold Gone16 at ha; rw [at_WORK, at_TOP] at ha; nums at ha
      rw [m4, m3, m2, m1]; simp only [word0]; repeat' split
      all_goals first | rfl | (exfalso; omega)
  · rintro l c5 ⟨rfl, r0, r3, r2, keep, gone⟩
    have x3 : (c5.reg 3).toNat = F.boss.toNat + 0xA000 := by rw [r3, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have x2 : (c5.reg 2).toNat = F.boss.toNat + 0xA000 + 32 * (2943 + 1) := by rw [r2, UInt64.toNat_add, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    refine far_ok r0 x3 x2 (by omega) (by omega) fun c6 m6 => ?_
    refine .code (U := fun l c' => (l = behind Code.loop) ∧ (c'.mem = c5.mem)) ?_ ?_
    · apply does; walk []; exact ⟨by decide +kernel, .now ⟨rfl, m6⟩⟩
    · rintro l c7 ⟨rfl, m7⟩
      have fr : ∀ (a : Nat), Stays16 e a → c7.mem a = c.mem a := fun a ha => by rw [m7]; exact keep a ha
      refine .now ⟨.inr (.inr ⟨rfl, ?_, H.keep fun a ha => fr a ?_, fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inr k), ?_⟩))))))), fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩), fun _ a ha => by rw [m7]; exact gone a ha⟩
      · subst he; refine ⟨?_, ?_, A.lo, A.hi, ?_, fun k hk => ?_⟩
        · rw [← A.ptr]; exact ld_congr fun i h1 h2 => fr i (by unfold Stays16; omega)
        · rw [← A.stop]; exact ld_congr fun i h1 h2 => fr i (by unfold Stays16; omega)
        · exact (slice_congr fun i h1 h2 => fr i (by unfold Stays16; omega)).trans A.recs
        · rw [← A.tab k hk]; exact ld_congr fun i h1 h2 => fr i (by unfold Stays16; nums at h1 h2 ⊢; omega)
      · unfold Stays16; nums at ha ⊢; rw [num_DEV] at ha; rw [at_WORK]; omega
      · congr 1; rw [← h.mem]; funext i; exact fr _ (by unfold Stays16; rw [at_TOP]; nums; omega)
/-! ## From the head of the loop on -/
theorem does_boss (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 13) (lo : 0x8000 ≤ nat4 r 4) (hi : nat4 r 4 + nat4 r 8 ≤ 0xA000) : Flow (Asked r p c.mem d) d (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.boss) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 13 Code.boss (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩⟩)) ?_
  intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
  · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩)
  · exact boss_ok g (H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)) k lo hi
theorem does_wipe (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 16) : Flow (fun d' l c' => (Asked r p c.mem d d' l c') ∧ (l = behind Code.loop → ∀ (a : Nat), Gone16 (p + 16 + (r.drop 16).length) a → c'.mem a = 0)) d (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  have apart : behind Code.stop ≠ behind Code.loop := by decide +kernel
  refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.wipe) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 16 Code.wipe (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩⟩)) ?_
  intro l c1 u; rcases u with ⟨rfl, m1, sh⟩ | ⟨rfl, g⟩
  · exact .now ⟨.inl ⟨rfl, rfl, by rw [m1]; exact H, .inl sh⟩, fun e => absurd e apart⟩
  · exact wiped_ok g (H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)) k
end Sand
