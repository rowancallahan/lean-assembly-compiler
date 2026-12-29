-- SPDX-License-Identifier: GPL-2.0-only
import Machine
import Round
/-! # Walking through the machine code of the base: the tools for it, and the end `stop` -/
namespace Asm
open Code Base
theorem ld_same (m : Mem) (a : Nat) (x : UInt64) : ld8 (write m a (word x)) a = x := by
  unfold ld8; have := slice_write m a (word x); rw [word_len] at this; rw [this, word_nat]; simp
theorem ld_other (m : Mem) (a b : Nat) (l : List UInt8) (h : b + 8 ≤ a ∨ a + l.length ≤ b) : ld8 (write m a l) b = ld8 m b := by unfold ld8; rw [slice_other _ _ _ _ _ h]
theorem ld_other' (m : Mem) (a b : Nat) (x : UInt64) (h : b + 8 ≤ a ∨ a + 8 ≤ b) : ld8 (write m a (word x)) b = ld8 m b := ld_other _ _ _ _ h
theorem ld_but {m m' : Mem} {a n b : Nat} (h : But m m' a n) (q : b + 8 ≤ a ∨ a + n ≤ b) : ld8 m' b = ld8 m b := by unfold ld8; rw [slice_congr fun i i1 i2 => h i (by omega)]
theorem ld_congr {m m' : Mem} {b : Nat} (h : ∀ i, b ≤ i → i < b + 8 → m' i = m i) : ld8 m' b = ld8 m b := by unfold ld8; rw [slice_congr h]
theorem write_but (m : Mem) (a : Nat) (l : List UInt8) (n : Nat) (h : l.length ≤ n) : But m (write m a l) a n := fun i hi => write_off _ _ _ _ (by omega)
theorem low_nat (x : UInt64) : ((x <<< 32) >>> 32).toNat = x.toNat % 4294967296 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega
theorem high_nat (x : UInt64) : (x >>> 32).toNat = x.toNat / 4294967296 := by
  rw [UInt64.toNat_shiftRight]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
/-- what is still to show when a piece of code has ended so -/
def Does (F : Firm) (P : Progs) (Good : List Screen → Prop) (Q : World → Prop) (rest : List Ins) (s : Screen) (t : List Screen) : Out → Prop
  | .goes n c => isPlace n ∧ Leads F P Good Q ⟨behind n, c, s, t⟩
  | .far r l c => Leads F P Good Q ⟨.jr r :: (l ++ rest), c, s, t⟩
  | .through c => Leads F P Good Q ⟨rest, c, s, t⟩
  | .bad => False
theorem does {l rest c s t} (h : Does F P Good Q rest s t (exec l c)) : Leads F P Good Q ⟨l ++ rest, c, s, t⟩ := by
  cases e : exec l c with
  | goes n c' => rw [e] at h; exact .goes e h.1 h.2
  | far r l' c' => rw [e] at h; exact .far e h
  | through c' => rw [e] at h; exact .through e h
  | bad => rw [e] at h; exact h.elim
theorem does_if {p : Prop} [Decidable p] {rest s t a b} : Does F P Good Q rest s t (if p then a else b) ↔ (p → Does F P Good Q rest s t a) ∧ (¬p → Does F P Good Q rest s t b) := by
  split <;> simp [*]
theorem does_goes {rest s t n c} : Does F P Good Q rest s t (.goes n c) ↔ isPlace n ∧ Leads F P Good Q ⟨behind n, c, s, t⟩ := .rfl
theorem does_far {rest s t r l c} : Does F P Good Q rest s t (.far r l c) ↔ Leads F P Good Q ⟨.jr r :: (l ++ rest), c, s, t⟩ := .rfl
theorem does_through {rest s t c} : Does F P Good Q rest s t (.through c) ↔ Leads F P Good Q ⟨rest, c, s, t⟩ := .rfl
theorem does_bad {rest s t} : Does F P Good Q rest s t .bad ↔ False := .rfl
theorem holds2 (a b : UInt64) : holds 2 a b = (a < b) := rfl
theorem holds3 (a b : UInt64) : holds 3 a b = (b ≤ a) := rfl
theorem holds4 (a b : UInt64) : holds 4 a b = (a = b) := rfl
theorem holds5 (a b : UInt64) : holds 5 a b = (a ≠ b) := rfl
instance (n) : Decidable (isPlace n) := by unfold isPlace; infer_instance
theorem num_V : V = 2200961024 := rfl
theorem num_W : Code.W = 2164260864 := rfl
theorem num_SIZE : Code.SIZE = 33554432 := rfl
theorem num_REC : REC = 2197815296 := rfl
theorem num_BUF : BUF = 2199912448 := rfl
theorem num_HANDLES : HANDLES = 2201026560 := rfl
theorem num_DEV : DEV = 2201092096 := rfl
theorem num_TABLE : TABLE = 2147491840 := rfl
theorem num_BLOCKS : BLOCKS = 2147492096 := rfl
theorem num_GRAPHICS : GRAPHICS = 2147492112 := rfl
theorem num_WORD : WORD = 2147492128 := rfl
theorem num_FONTS : FONTS = 2147495936 := rfl
theorem num_WORK : WORK = 2281701376 := rfl
theorem num_TOP : TOP = 2684354560 := rfl
theorem num_LIMIT : LIMIT = 2214592512 := rfl
theorem num_ld {m : Mem} (a b : Nat) (h : a = b) : ld8 m a = ld8 m b := by rw [h]
/-- the constants as numbers -/
macro "nums" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [num_V, num_W, num_SIZE, num_REC, num_BUF, num_HANDLES, num_DEV, num_TABLE, num_BLOCKS, num_GRAPHICS, num_WORD, num_FONTS, num_WORK, num_TOP, num_LIMIT, Nat.reduceAdd, Nat.reduceSub] $(loc)?)
/-- goes through a piece of code, instruction by instruction; `h ..`: what the memory holds -/
macro "walk" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [vars, Code.low, Code.real, Code.gate, Code.good, Code.peek, Code.inside, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.append_nil]
  try nums
  simp only [exec, Cpu.set, Cpu.put, Cpu.addr, Nat.reduceEqDiff, reduceIte]
  simp [off, num_V, num_W, num_SIZE, num_REC, num_BUF, num_HANDLES, num_DEV, num_TABLE, num_BLOCKS, num_GRAPHICS, num_WORD, num_FONTS, num_WORK, num_TOP, num_LIMIT, canRead, canWrite, below, atLeast, equal, unequal, holds2, holds3, holds4, holds5,
    does_if, does_goes, does_far, does_through, does_bad, ld_same, ld_other', $ts,*]))
/-- a call of the firmware that is not a wait for a key -/
theorem call {l c s t r} (n : Nat) (hr : c.reg r = F.gate) (h15 : c.reg 15 = place n) (hp : isPlace n) (no : c.reg 0 ≠ F.fn 96) (q : Asks F c) (k : ∀ c' s', Reply F c s t.length c' s' → Leads F P Good Q ⟨behind n, c', s', t⟩) : Leads F P Good Q ⟨.jr r :: l, c, s, t⟩ :=
  .gate hr h15 hp (fun e => absurd e no) q fun c' s' h => by rw [if_neg no] at h ⊢; exact k c' s' h
theorem call_wait {l c s t r} (n : Nat) (hr : c.reg r = F.gate) (h15 : c.reg 15 = place n) (hp : isPlace n) (e : c.reg 0 = F.fn 96) (g : Good (s :: t)) (q : Asks F c) (k : ∀ c' s', Reply F c s (t.length + 1) c' s' → Leads F P Good Q ⟨behind n, c', s', s :: t⟩) : Leads F P Good Q ⟨.jr r :: l, c, s, t⟩ :=
  .gate hr h15 hp (fun _ => g) q fun c' s' h => by rw [if_pos e] at h ⊢; exact k c' s' h
/-- the four numbers that `stop` needs -/
structure Voice (F : Firm) (m : Mem) : Prop where
  add : ld8 m (V + 16) = F.add
  gate : ld8 m (V + 32) = F.gate
  say : ld8 m (V + 80) = F.w8 (F.output + 8)
  me : ld8 m (V + 88) = F.output
def stopCode : List Ins := List.flatten [vars, Code.real 2 WORD, [.ld 1 11 88, .ld 0 11 80], [.adr 15 214, .ld 14 11 32, .jr 14]]
theorem at_stop : behind stop = stopCode ++ (behind stop).drop stopCode.length := by decide +kernel
theorem at_214 : behind 214 = (vars ++ [.lab 215]) ++ behind 215 := by decide +kernel
/-- the end: a word on the screen, and then nothing more, for ever -/
theorem dead (A : F.Apart) {c s t} (h : Voice F c.mem) (hq : ∀ c s, Q ⟨behind 215, c, s, t⟩) : Leads F P Good Q ⟨behind stop, c, s, t⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; nums at h1 h2 h3 h4
  rw [at_stop]; apply does; unfold stopCode; walk [h1, h2, h3, h4]
  have no : F.w8 (F.output + 8) ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call 214 rfl rfl (by decide +kernel) no (.say rfl rfl (by show (2147492128 : UInt64) + F.add = _; unfold Firm.real; nums; rfl)) fun c' s' _ => ?_
  rw [at_214]; apply does; walk []
  exact .here (hq _ _)
end Asm
