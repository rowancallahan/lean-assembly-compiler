-- SPDX-License-Identifier: GPL-2.0-only
import CarryTyped
/-! # rounds.lean: from the beginning of the process to its end -/
namespace Files
/-- the number with which run.S begins a command: `cp` begins with its first file -/
def Cmd.start (c : Cmd) : UInt8 := match c with | .cp => 26 | c => c.byte
theorem Cmd.start_eq {c : Cmd} (h : c ≠ .cp) : c.start = c.byte := by cases c <;> first | rfl | exact absurd rfl h
end Files
namespace Carry
open Code Base Asm Files
variable {E : Env} {n : Nat} {old : List UInt8} {cmd : Cmd} {byte : UInt8} {words : List _root_.Text} {Good : List Order → Prop} {Q : World → Prop}
/-- **what a process is given**: `sys` has put the words where rdi says, rsi bytes, and the rights at 0x801FF100; the first space to write is the workspace. The number at 16 of `V` is 0, as all of the memory -/
structure Fresh (E : Env) (n : Nat) (words : List _root_.Text) (c : Cpu) : Prop where
  gate : E.gate = UInt64.ofNat Rounds.GATE
  nano : E.nano = UInt64.ofNat Rounds.NANO
  stop : E.stop = UInt64.ofNat Rounds.STOP
  said : E.said = spoken words
  «from» : c.reg 7 = 0x81000000
  length : c.reg 6 = UInt64.ofNat (spoken words).length
  line : slice c.mem 0x81000000 (spoken words).length = spoken words
  small : (spoken words).length + 1 < 2 ^ 20
  ends : ∀ w ∈ words, 0 ∉ w
  first : ld8 c.mem 0x801FF190 = UInt64.ofNat E.first
  count : ld8 c.mem 0x801FF198 = UInt64.ofNat E.count
  many : E.count = n
  all : E.count < 2 ^ 63
  long : ld8 c.mem 2196766736 = 0
def placesCode : List Ins := [.num 3 Rounds.V, .num 0 Rounds.GATE, .st 3 80 0, .num 0 Rounds.NANO, .st 3 88 0, .num 0 Rounds.STOP, .st 3 96 0, .st 3 48 6, .num 2 Rounds.RIGHTS, .ld 0 2 144, .st 3 0 0, .ld 0 2 152, .st 3 8 0, .lab 48]
def wordsCode : List Ins := [.cmpi 6 (Rounds.FULL - 1), .jcc atLeast Rounds.long, .num 1 Rounds.INPUT, .stb 1 0 10, .mov 1 6, .mov 6 7, .num 7 (Rounds.INPUT + 1), .adr 15 46, .jmp Rounds.copy]
theorem at_prog : prog = placesCode ++ behind 48 := by decide +kernel
theorem at_48 : behind 48 = wordsCode ++ (behind 48).drop 9 := by decide +kernel
theorem at_46 : behind 46 = [.num 1 Rounds.INPUT, .mov 6 7, .sub 6 1, .lab 47] ++ behind 47 := by decide +kernel
/-- **the words get in front of the nano program**, behind the number of the command, r10 -/
theorem words_ok {c : Cpu} {o f k op} (H : Home E old op c.mem) (sa : E.said = spoken words) (ends : ∀ w ∈ words, 0 ∉ w) (cn : E.count = n) (h10 : c.reg 10 = UInt64.ofNat byte.toNat) (h6 : c.reg 6 = UInt64.ofNat E.said.length) (h7 : c.reg 7 = 2164260864)
    (go : ∀ c', Typed E n old byte words c' → Leads E Good Q ⟨behind 47, c', o, f, k⟩) : Leads E Good Q ⟨behind 48, c, o, f, k⟩ := by
  have sm := H.fit; have ln' := H.said; rw [sa] at sm h6 ln'
  have ge : ¬ (1048575 : UInt64) ≤ UInt64.ofNat (spoken words).length := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  rw [at_48]; apply does; unfold wordsCode; steps [h6, h7, h10, ge]
  refine ⟨by decide +kernel, copy_in (n := (spoken words).length) (x := 0x81000000) (y := 2185232385) (L := 46) (by simp) (by decide +kernel) (by simp) (by simp) (by simp; omega) (by omega) ⟨by omega, by omega⟩ fun c' like m r7 => ?_⟩
  simp only at m
  rw [slice_other _ _ _ _ _ (by simp only [List.length_singleton]; omega), ln', show (2185232385 : Nat) = 2185232384 + [byte].length from rfl, write_append] at m
  have ln : ([byte] ++ spoken words).length = (spoken words).length + 1 := by simp
  have r7' : c'.reg 7 - 2185232384 = UInt64.ofNat (lineIn byte words).length := UInt64.toNat_inj.1 (by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, r7]; simp; omega), r7, UInt64.toNat_ofNat']; show _ = ([byte] ++ spoken words).length % _; rw [ln]; simp only [UInt64.reduceToNat]; omega)
  rw [at_46]; apply does; steps []
  refine go _ ⟨⟨op, by simp only; rw [m]; exact H.write (.inl ⟨by omega, by rw [ln]; omega⟩)⟩, cn, ?_, by simpa using r7', by show ([byte] ++ spoken words).length < _; rw [ln]; exact sm, ends⟩
  show slice c'.mem _ ([byte] ++ spoken words).length = [byte] ++ spoken words
  rw [m]; exact slice_write ..
/-- **the first piece hands over the words as `Typed` says**, if the number of the command is in r10 -/
theorem handed_on {c : Cpu} {o f k} (F : Fresh E n words c) (h10 : c.reg 10 = UInt64.ofNat byte.toNat) (go : ∀ c', Typed E n [] byte words c' → Leads E Good Q ⟨behind 47, c', o, f, k⟩) : Leads E Good Q ⟨prog, c, o, f, k⟩ := by
  have h2 := F.first; have h3 := F.count; have h7 := F.«from»; have h6 := F.length; have sm := F.small
  have h2 : ld8 c.mem 2149577104 = _ := h2
  have h3 : ld8 c.mem 2149577112 = _ := h3
  rw [at_prog]; apply does; unfold placesCode; simp only [Rounds.RIGHTS, Rounds.GATE, Rounds.NANO, Rounds.STOP]; steps [h2, h3, h6]
  refine words_ok (op := (ld8 c.mem 2196766824).toNat) ?_ F.said F.ends F.many (by simpa using h10) (by simp [h6, F.said]) (by simpa using h7) go
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => by simp at hi, ?_, ?_, by rw [F.said]; exact sm, by simp, F.all⟩
  · simp [ld_same, ld_other']
  · simp [ld_same]
  · refine Eq.trans ?_ F.long; simp [ld_other']
  · rw [F.gate]; simp [ld_same, ld_other']; rfl
  · rw [F.nano]; simp [ld_same, ld_other']; rfl
  · rw [F.stop]; simp [ld_same, ld_other']; rfl
  · simp [ld_other']
  · rw [F.said]; simp [ld_same, ld_other']
  · rw [F.said]; simp only; repeat rw [slice_other _ _ _ _ _ (by rw [word_len]; omega)]
    exact F.line
/-- **The machine code does what is typed**, from the first instruction of rounds.lean on. It asks for no write before the first file of `cp` is read; then for a flush, and then for the orders of `change`, for the operation that is meant (`Meant`); how it ends: `Told` -/
theorem spoken_typed (hD : Full E.disk) (P : Follows E.prog Change.m) (range : n < 2 ^ 32) {c : Cpu} (F : Fresh E n words c) (h10 : c.reg 10 = UInt64.ofNat cmd.start.toNat) (k : Nat) :
    Leads E (Early (Meant E n cmd words)) (Told E n cmd words) ⟨prog, c, [], false, k⟩ := by
  refine handed_on F h10 fun c1 T => ?_
  by_cases y : cmd = .cp
  rotate_left
  · rw [Cmd.start_eq y] at T; exact typed hD P range T (fun z => absurd z y) k
  subst y
  cases k with
  | zero =>
    obtain ⟨o0, H⟩ := T.home; have a := H.nano
    rw [at_47]; apply does; unfold callCode; steps [a]
    exact .last (by simp)
  | succ k =>
    have bad : ∀ w, Ended E w → w.cpu.reg 8 ≠ 0 → w.log = [] → ((w.cpu.reg 8).toNat ≤ 6 → w.failed = false) → Told E n .cp words w := fun w e z l y => ⟨e, fun r => absurd r z, fun _ s => ⟨.inr ⟨rfl, l⟩, y s⟩, fun _ _ => ⟨l, fun q => absurd rfl q⟩⟩
    refine first_ok P T range (fun w e z l => bad w e (fun r => by rw [r] at z; exact absurd z (by decide)) l fun s => by omega) fun p c2 hp s G => ?_
    exact reads hD s P G (.inl rfl) bad (fun k x c3 tx A => words_ok (byte := Cmd.cp.byte) A.home F.said F.ends F.many A.r10 A.r6 A.r7 fun c4 T4 => typed hD P range T4 (fun _ => ⟨p, hp, tx⟩) k) k
/-- there is such a beginning, for all numbers and words that are not too long; in it are no words but these, no rights but these, and nothing else -/
theorem fresh_some (E : Env) (words : List _root_.Text) (h1 : E.gate = UInt64.ofNat Rounds.GATE) (h2 : E.nano = UInt64.ofNat Rounds.NANO) (h3 : E.stop = UInt64.ofNat Rounds.STOP) (sa : E.said = spoken words) (few : E.count < 2 ^ 63) (small : (spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) :
    ∃ c, Fresh E E.count words c := by
  let m0 : Mem := write (fun _ => 0) 0x81000000 (spoken words)
  let m : Mem := write (write m0 0x801FF190 (word (UInt64.ofNat E.first))) 0x801FF198 (word (UInt64.ofNat E.count))
  refine ⟨⟨fun i => if i = 7 then 0x81000000 else UInt64.ofNat (spoken words).length, none, m⟩, h1, h2, h3, sa, rfl, rfl, ?_, small, ends, ?_, ?_, rfl, few, ?_⟩
  · simp only [m]; repeat rw [slice_other _ _ _ _ _ (by rw [word_len]; omega)]
    exact slice_write ..
  · simp only [m]; simp [ld_same, ld_other']
  · simp only [m]; simp [ld_same]
  · refine Eq.trans (b := ld8 (fun _ => 0) 2196766736) (ld_congr fun i i1 i2 => ?_) (by decide +kernel)
    simp only [m, m0]; rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by omega)]
end Carry
