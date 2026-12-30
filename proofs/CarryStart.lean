-- SPDX-License-Identifier: GPL-2.0-only
import CarryTyped
/-! # rounds.lean: from the beginning of the process to the typed words in its own memory -/
namespace Carry
open Code Base Asm Files
variable {E : Env} {n : Nat} {old : List UInt8} {cmd : Cmd} {words : List _root_.Text} {Good : List Order → Prop} {Q : World → Prop}
/-- the words as `sys` gives them, a 0 behind each -/
def spoken (words : List _root_.Text) : List UInt8 := words.flatMap (· ++ [0])
/-- **what a process is given**: `sys` has put the words where rdi says, rsi bytes, and the rights at 0x801FF100; the first space to write is the workspace. For `cp` the content of the first file is at `NEW`, its length at 16 of `V`; else `old` is empty, and the memory is as `sys` gives it, zero -/
structure Fresh (E : Env) (n : Nat) (old : List UInt8) (words : List _root_.Text) (c : Cpu) : Prop where
  gate : E.gate = UInt64.ofNat Rounds.GATE
  nano : E.nano = UInt64.ofNat Rounds.NANO
  stop : E.stop = UInt64.ofNat Rounds.STOP
  «from» : c.reg 7 = 0x81000000
  length : c.reg 6 = UInt64.ofNat (spoken words).length
  line : slice c.mem 0x81000000 (spoken words).length = spoken words
  small : (spoken words).length + 1 < 2 ^ 20
  ends : ∀ w ∈ words, 0 ∉ w
  first : ld8 c.mem 0x801FF190 = UInt64.ofNat E.first
  count : ld8 c.mem 0x801FF198 = UInt64.ofNat E.count
  many : E.count = n
  all : E.count < 2 ^ 63
  long : ld8 c.mem 2196766736 = UInt64.ofNat old.length
  new : ∀ i < old.length, c.mem (2188378112 + i) = old.getD i 0
  room : old.length ≤ 2097152
def placesCode : List Ins := [.num 3 Rounds.V, .num 0 Rounds.GATE, .st 3 80 0, .num 0 Rounds.NANO, .st 3 88 0, .num 0 Rounds.STOP, .st 3 96 0, .st 3 48 6, .num 2 Rounds.RIGHTS, .ld 0 2 144, .st 3 0 0, .ld 0 2 152, .st 3 8 0]
def wordsCode : List Ins := [.cmpi 6 (Rounds.FULL - 1), .jcc atLeast Rounds.long, .num 1 Rounds.INPUT, .stb 1 0 10, .mov 1 6, .mov 6 7, .num 7 (Rounds.INPUT + 1), .adr 15 46, .jmp Rounds.copy]
theorem at_prog : prog = placesCode ++ (wordsCode ++ prog.drop 22) := by decide +kernel
theorem at_46 : behind 46 = [.num 1 Rounds.INPUT, .mov 6 7, .sub 6 1, .lab 47] ++ behind 47 := by decide +kernel
/-- **the first piece hands over the words as `Typed` says**, if the number of the command is in r10 -/
theorem handed_on {c : Cpu} {o f k} (F : Fresh E n old words c) (h10 : c.reg 10 = UInt64.ofNat cmd.byte.toNat) (go : ∀ c', Typed E n old cmd words c' → Leads E Good Q ⟨behind 47, c', o, f, k⟩) : Leads E Good Q ⟨prog, c, o, f, k⟩ := by
  have h2 := F.first; have h3 := F.count; have h7 := F.«from»; have h6 := F.length; have sm := F.small
  have h2 : ld8 c.mem 2149577104 = _ := h2
  have h3 : ld8 c.mem 2149577112 = _ := h3
  have ge : ¬ (1048575 : UInt64) ≤ UInt64.ofNat (spoken words).length := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  rw [at_prog]; apply does; unfold placesCode; simp only [Rounds.RIGHTS, Rounds.GATE, Rounds.NANO, Rounds.STOP]; steps [h2, h3, h6]
  apply does; unfold wordsCode; steps [h6, h7, h10, ge]
  refine ⟨by decide +kernel, copy_in (n := (spoken words).length) (x := 0x81000000) (y := 2185232385) (L := 46) (by simp) (by decide +kernel) (by simp) (by simp) (by simp; omega) (by omega) ⟨by omega, by omega⟩ fun c' like m r7 => ?_⟩
  simp only at m
  have sp : slice (write (write (write (write (write (write (write c.mem 2196766800 (word 2147483664)) 2196766808 (word 2147491840)) 2196766816 (word 2147483672)) 2196766768 (word (UInt64.ofNat (spoken words).length))) 2196766720 (word (UInt64.ofNat E.first))) 2196766728 (word (UInt64.ofNat E.count))) 2185232384 [cmd.byte]) 2164260864 (spoken words).length = spoken words := by
    refine Eq.trans (slice_congr fun i i1 i2 => ?_) F.line
    rw [write_off _ _ _ _ (by simp; omega)]; repeat rw [write_off _ _ _ _ (by rw [word_len]; omega)]
  rw [sp, show (2185232385 : Nat) = 2185232384 + [cmd.byte].length from rfl, write_append] at m
  generalize hm : write (write (write (write (write (write c.mem 2196766800 (word 2147483664)) 2196766808 (word 2147491840)) 2196766816 (word 2147483672)) 2196766768 (word (UInt64.ofNat (spoken words).length))) 2196766720 (word (UInt64.ofNat E.first))) 2196766728 (word (UInt64.ofNat E.count)) = m1 at m
  have ln : ([cmd.byte] ++ spoken words).length = (spoken words).length + 1 := by simp
  have keep : ∀ b x, ld8 m1 b = x → 2190475264 ≤ b → ld8 c'.mem b = x := fun b x h g => by rw [← h, m]; exact ld_congr fun i i1 i2 => write_off _ _ _ _ (by rw [ln]; omega)
  have H : Home E old (ld8 c.mem 2196766824).toNat c'.mem := by
    refine ⟨keep _ _ ?_ (by omega), keep _ _ ?_ (by omega), keep _ _ ?_ (by omega), keep _ _ ?_ (by omega), keep _ _ ?_ (by omega), keep _ _ ?_ (by omega), keep _ _ ?_ (by omega), fun i hi => ?_, F.room, F.all⟩
    · rw [← hm]; simp [ld_same, ld_other']
    · rw [← hm]; simp [ld_same]
    · rw [← hm, ← F.long]; simp [ld_other']
    · rw [← hm, F.gate]; simp [ld_same, ld_other']; rfl
    · rw [← hm, F.nano]; simp [ld_same, ld_other']; rfl
    · rw [← hm, F.stop]; simp [ld_same, ld_other']; rfl
    · rw [← hm]; simp [ld_other']
    · have r := F.room
      rw [m, write_off _ _ _ _ (by rw [ln]; omega), ← hm]; repeat rw [write_off _ _ _ _ (by rw [word_len]; omega)]
      exact F.new i hi
  have g : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 7 → c'.reg i = _ := like
  have r7' : c'.reg 7 - 2185232384 = UInt64.ofNat (lineIn cmd.byte words).length := UInt64.toNat_inj.1 (by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, r7]; simp; omega), r7, UInt64.toNat_ofNat']; show _ = ([cmd.byte] ++ spoken words).length % _; rw [ln]; simp only [UInt64.reduceToNat]; omega)
  rw [at_46]; apply does; steps []
  refine go _ ⟨⟨_, H⟩, F.many, ?_, by simpa using r7', by show ([cmd.byte] ++ spoken words).length < _; rw [ln]; exact F.small, F.ends⟩
  show slice c'.mem _ ([cmd.byte] ++ spoken words).length = [cmd.byte] ++ spoken words
  rw [m]; exact slice_write ..
/-- **The machine code does what is typed**, from the first instruction of rounds.lean on: see `typed` -/
theorem spoken_typed (hD : Full E.disk) (P : Follows E.prog Change.m) (range : n < 2 ^ 32) {c : Cpu} (F : Fresh E n old words c) (h10 : c.reg 10 = UInt64.ofNat cmd.byte.toNat) (k : Nat) :
    Leads E (Early (Meant E n old cmd words)) (fun w => Ended E w ∧ (w.cpu.reg 8 = 0 → ∃ os, w.log = .flush :: os ∧ Meant E n old cmd words os) ∧ (w.cpu.reg 8 ≠ 0 → (w.cpu.reg 8).toNat ≤ 6 → w.log = [.flush]) ∧
      ∀ u, wanted old cmd words = .error u → w.log = [] ∧ (w.cpu.reg 8 = UInt64.ofNat u.code ∨ w.cpu.reg 8 = 8)) ⟨prog, c, [], false, k⟩ :=
  handed_on F h10 fun _ T => typed hD P range T k
/-- there is such a beginning, for all numbers and words that are not too long; in it are no words but these, no rights but these, and nothing else but what is for `cp` -/
theorem fresh_some (E : Env) (old : List UInt8) (words : List _root_.Text) (h1 : E.gate = UInt64.ofNat Rounds.GATE) (h2 : E.nano = UInt64.ofNat Rounds.NANO) (h3 : E.stop = UInt64.ofNat Rounds.STOP) (few : E.count < 2 ^ 63) (room : old.length ≤ 2097152) (small : (spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) :
    ∃ c, Fresh E E.count old words c := by
  let m0 : Mem := write (write (fun _ => 0) 2188378112 old) 0x81000000 (spoken words)
  let m : Mem := write (write (write m0 0x801FF190 (word (UInt64.ofNat E.first))) 0x801FF198 (word (UInt64.ofNat E.count))) 2196766736 (word (UInt64.ofNat old.length))
  have low : ∀ i, 0x81000000 ≤ i → i < 2196766720 → m i = m0 i := fun i h hi => by
    simp only [m]; repeat rw [write_off _ _ _ _ (by rw [word_len]; omega)]
  refine ⟨⟨fun i => if i = 7 then 0x81000000 else UInt64.ofNat (spoken words).length, none, m⟩, h1, h2, h3, rfl, rfl, ?_, small, ends, ?_, ?_, rfl, few, ?_, fun i hi => ?_, room⟩
  · simp only; rw [slice_congr fun i i1 i2 => low i i1 (by omega)]; exact slice_write ..
  iterate 3 simp only [m]; simp [ld_same, ld_other']
  · simp only; rw [low _ (by omega) (by omega)]; simp only [m0]; rw [write_off _ _ _ _ (by omega)]; unfold Base.write; rw [if_pos (by omega), Nat.add_sub_cancel_left]
end Carry
