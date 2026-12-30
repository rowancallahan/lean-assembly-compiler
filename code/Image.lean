-- SPDX-License-Identifier: GPL-2.0-only
import System
/-! # The bytes of the image, as start/base.lean writes them, are what code/System.lean wants to find in the memory -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm Base
set_option autoImplicit false
theorem pad_len (n : Nat) (l : List UInt8) (h : l.length ≤ n) : (pad n l).length = n := by simp [pad]; omega
theorem get_left {A : Type} {z : A} {l r : List A} {i : Nat} (h : i < l.length) : (l ++ r).getD i z = l.getD i z := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem get_right {A : Type} {z : A} {l r : List A} {i n : Nat} (e : l.length = n) (h : n ≤ i) : (l ++ r).getD i z = r.getD (i - n) z := by subst e; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
theorem get_pad {l : List UInt8} {n i : Nat} (h : i < l.length) : (pad n l).getD i 0 = l.getD i 0 := get_left h
theorem up_le (n : Nat) : n ≤ up16 n ∧ up16 n % 16 = 0 := by unfold up16; omega
def spot (ps : List (List UInt8)) (k : Nat) : Nat := (spots PROGRAMS ps).getD k 0
theorem spots_ok : ∀ (ps : List (List UInt8)) (a k : Nat) (h : k < ps.length), a % 16 = 0 → ∃ d, (spots a ps).getD k 0 = a + d ∧ d % 16 = 0 ∧ d + up16 ps[k].length ≤ (ps.flatMap fun p => pad (up16 p.length) p).length ∧ ∀ i < ps[k].length, (ps.flatMap fun p => pad (up16 p.length) p).getD (d + i) 0 = ps[k].getD i 0 := by
  intro ps; induction ps with
  | nil => intro a k h; cases h
  | cons p ps ih =>
    intro a k h ha; have u := up_le p.length; have pl := pad_len _ p u.1
    cases k with
    | zero => exact ⟨0, rfl, rfl, by simp [pl], fun i hi => by simp only [List.getElem_cons_zero] at hi ⊢; rw [Nat.zero_add, List.flatMap_cons, get_left (by omega), get_pad hi]⟩
    | succ k =>
      obtain ⟨d, e1, e2, e3, e4⟩ := ih (a + up16 p.length) k (by simpa using h) (by omega)
      refine ⟨up16 p.length + d, by rw [spots, List.getD_cons_succ, e1]; omega, by omega, by simp only [List.getElem_cons_succ, List.flatMap_cons, List.length_append, pl]; omega, fun i hi => ?_⟩
      simp only [List.getElem_cons_succ] at hi ⊢; rw [List.flatMap_cons, get_right pl (by omega), ← e4 i hi]; congr 1; omega
/-- **what is wanted of the font and the programs**: they fit -/
structure Fits (font : List UInt8) (ps : List (List UInt8)) : Prop where
  count : ps.length = MANY
  small : font.length ≤ 65536
  all : (image font ps).length ≤ Code.W - START
theorem g1 : TABLE - START = 8192 := rfl
theorem g2 : BLOCKS - START = 10240 := rfl
theorem g3 : BLOCKS - TABLE = 2048 := rfl
theorem g4 : FONTS - START = 12288 := rfl
theorem g5 : FONTS - BLOCKS = 2048 := rfl
theorem g6 : PROGRAMS - START = 81920 := rfl
theorem g7 : PROGRAMS = 2147565568 := rfl
theorem g8 : START = 2147483648 := rfl
theorem g9 : Code.W = 2164260864 := rfl
theorem g10 : BLOCKS - 8 - TABLE = 2040 := rfl
macro "gap" : tactic => `(tactic| (have := g1; have := g2; have := g3; have := g4; have := g5; have := g6; have := g7; have := g8; have := g9; omega))
theorem base_len : (assemble (start ++ base)).length ≤ TABLE - START := by decide +kernel
theorem spots_len : ∀ (ps : List (List UInt8)) (a : Nat), (spots a ps).length = ps.length := by intro ps; induction ps with | nil => intro _; rfl | cons p ps ih => intro a; simp [spots, ih]
theorem le8_len (n : Nat) : (Code.le8 n).length = 8 := rfl
theorem flat8 (l : List Nat) : (l.flatMap Code.le8).length = 8 * l.length := by induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, le8_len]; simp; omega
def tables (font : List UInt8) (ps : List (List UInt8)) : List UInt8 := pad (BLOCKS - 8 - TABLE) ((spots PROGRAMS ps).flatMap Code.le8) ++ Code.le8 font.length
theorem tables_len' {font ps} (c : ps.length = MANY) : (tables font ps).length = 2048 := by rw [tables, List.length_append, pad_len _ _ (by rw [flat8, spots_len, c]; decide), le8_len]; rfl
theorem tables_len {font ps} (h : Fits font ps) : (tables font ps).length = 2048 := tables_len' h.count
theorem image_is (font ps) : image font ps = pad (TABLE - START) (assemble (start ++ base)) ++ (tables font ps ++ (pad (FONTS - BLOCKS) phrases ++ (pad 0x11000 font ++ ps.flatMap fun p => pad (up16 p.length) p))) := rfl
section
variable {font : List UInt8} {ps : List (List UInt8)} (h : Fits font ps)
include h
theorem in_base {i : Nat} (hi : i < (assemble (start ++ base)).length) : (image font ps).getD i 0 = (assemble (start ++ base)).getD i 0 := by
  rw [image_is, get_left (by rw [pad_len _ _ base_len]; exact Nat.lt_of_lt_of_le hi base_len), get_pad hi]
theorem in_tables {i : Nat} (hi : i < 2048) : (image font ps).getD (TABLE - START + i) 0 = (tables font ps).getD i 0 := by
  have := tables_len h
  rw [image_is, get_right (pad_len _ _ base_len) (by omega), Nat.add_sub_cancel_left, get_left (by change i < (tables font ps).length; omega)]
theorem in_phrases {i : Nat} (hi : i < phrases.length) : (image font ps).getD (BLOCKS - START + i) 0 = phrases.getD i 0 := by
  have := tables_len h; have l : phrases.length = 42 := rfl
  rw [image_is, get_right (pad_len _ _ base_len) (by gap), get_right (show (tables font ps).length = BLOCKS - TABLE from this) (by gap),
    get_left (by rw [pad_len _ _ (by decide)]; gap), get_pad (by gap)]; congr 1; gap
theorem in_font {i : Nat} (hi : i < font.length) : (image font ps).getD (FONTS - START + i) 0 = font.getD i 0 := by
  have := tables_len h; have f := h.small
  rw [image_is, get_right (pad_len _ _ base_len) (by gap), get_right (show (tables font ps).length = BLOCKS - TABLE from this) (by gap),
    get_right (pad_len _ _ (by decide)) (by gap), get_left (by rw [pad_len _ _ (by omega)]; gap), get_pad (by gap)]; congr 1; gap
theorem in_program {k : Nat} (hk : k < ps.length) : PROGRAMS ≤ spot ps k ∧ spot ps k % 16 = 0 ∧ spot ps k + ps[k].length ≤ Code.W ∧ ∀ i < ps[k].length, (image font ps).getD (spot ps k - START + i) 0 = ps[k].getD i 0 := by
  have t := tables_len h; have f := h.small; obtain ⟨d, e1, e2, e3, e4⟩ := spots_ok ps PROGRAMS k hk (by decide); have u := up_le ps[k].length; have a := h.all
  have a1 := pad_len _ _ base_len; have a2 : (tables font ps).length = BLOCKS - TABLE := t; have a3 := pad_len (FONTS - BLOCKS) phrases (by decide); have a4 := pad_len 0x11000 font (by omega)
  have total : (image font ps).length = PROGRAMS - START + (ps.flatMap fun p => pad (up16 p.length) p).length := by
    rw [image_is, List.length_append, List.length_append, List.length_append, List.length_append, a1, a2, a3, a4]; gap
  unfold spot; rw [e1]; refine ⟨by omega, by gap, by rw [total] at a; gap, fun i hi => ?_⟩
  rw [← e4 i hi]; rw [image_is]
  rw [get_right (pad_len _ _ base_len) (by gap), get_right (show (tables font ps).length = BLOCKS - TABLE from t) (by gap),
    get_right (pad_len _ _ (by decide)) (by gap), get_right (pad_len _ _ (by omega)) (by gap)]
  exact congrArg (fun n => List.getD _ n 0) (by gap)
end
/-! ## The start -/
/-- the bytes that are code: the base's own, and the programs' -/
def InCode (ps : List (List UInt8)) (a : Nat) : Prop := (START ≤ a ∧ a < START + (assemble (start ++ base)).length) ∨ ∃ k, ∃ _ : k < ps.length, spot ps k ≤ a ∧ a < spot ps k + ps[k].length
/-- **what is assumed of start/entry.S**, and nothing else: the image is in its place, its code as code and the rest as data (Kraken keeps the two apart); the memory that belongs to the base is there, with anything in it; five numbers are in registers; no code of ours is at the address of the gate, and nothing outside the image counts as code: to go there is an error in the model; the first instruction is the first of the base -/
structure Entered (F : Firm) (font : List UInt8) (ps : List (List UInt8)) (s : X86KState) : Prop where
  code : ∀ a < 2 ^ 64, InCode ps a → s.code (UInt64.ofNat a) = some ((image font ps).getD (a - START) 0)
  data : ∀ a, TABLE ≤ a → a < PROGRAMS → s.core.data.dmem[BitVec.ofNat 64 a]? = some ((image font ps).getD (a - START) 0)
  own : ∀ a < 2 ^ 64, (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome ↔ Own a
  add : rg s.core.data 12 = F.add
  boot : rg s.core.data 6 = F.boot
  gate : rg s.core.data 14 = F.gate
  system : rg s.core.data 13 = F.system
  copy : rg s.core.data 7 = F.copy
  away : s.code F.gate = none
  only : ∀ a, s.code a ≠ none → InCode ps a.toNat
  first : UInt64.ofBitVec s.core.pc.toBitVec = UInt64.ofNat START
/-- the programs, as the base knows them -/
noncomputable def progs (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) (ps : List (List UInt8)) : Progs := ⟨fun k x => if k < MANY then semOf (src k) (comp k) x else none, fun k => UInt64.ofNat (spot ps k)⟩
theorem place_bytes : ∀ (l : List Ins) (p : Nat) (B : List UInt8), B = (places p l).flatMap (fun x => x.2.bytes lab x.1) → ∀ x ∈ places p l, p ≤ x.1 ∧ x.1 - p + (x.2.bytes lab x.1).length ≤ B.length ∧ ∀ i (h : i < (x.2.bytes lab x.1).length), B.getD (x.1 - p + i) 0 = (x.2.bytes lab x.1)[i] := by
  intro l; induction l with
  | nil => intro p B _ x hx; cases hx
  | cons j l ih =>
    intro p B e x hx; rw [places, List.flatMap_cons] at e; subst e
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨Nat.le_refl _, by simp, fun i h => ?_⟩; rw [Nat.sub_self, Nat.zero_add]; dsimp only at h ⊢; rw [get_left h]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · obtain ⟨q1, q2, q3⟩ := ih _ _ rfl x hx; have e := len_same lab (fun _ => 0) p j
      refine ⟨by omega, by rw [List.length_append]; dsimp only at *; omega, fun i h => ?_⟩
      rw [get_right e (by omega), ← q3 i h]; exact congrArg (fun n => List.getD _ n 0) (by omega)
theorem flat_at (l : List Nat) : ∀ (k i : Nat), i < 8 → k < l.length → (l.flatMap Code.le8).getD (8 * k + i) 0 = (Code.le8 (l.getD k 0)).getD i 0 := by
  induction l with
  | nil => intro k i _ h; cases h
  | cons a l ih =>
    intro k i hi h; cases k with
    | zero => rw [List.flatMap_cons, get_left (by rw [le8_len]; omega), Nat.mul_zero, Nat.zero_add]; rfl
    | succ k => rw [List.flatMap_cons, get_right (le8_len a) (by omega), List.getD_cons_succ, ← ih k i hi (by simpa using h)]; exact congrArg (fun n => List.getD _ n 0) (by omega)
theorem all_bytes : assemble (start ++ base) = (places START prog).flatMap (fun x => x.2.bytes lab x.1) := by
  rw [show start ++ base = prog by unfold prog; rfl]; exact congrArg (fun f => List.flatMap f (places START prog)) (funext fun ⟨p, i⟩ => rfl)
theorem begin_of {F src comp font ps s} (h : Fits font ps) (made : ∀ k < MANY, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (same : ∀ k (q : k < ps.length), ps[k] = (comp k).code) (E : Entered F font ps s) : Begin F (progs src comp ps) src comp font s := by
  have L := base_len; have n := h.count
  have sp : ∀ k < MANY, (UInt64.ofNat (spot ps k)).toNat = spot ps k := fun k q => un _ (by have := (in_program h (k := k) (by omega)).2.2.1; rw [g9] at this; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) this) (by decide))
  have md : ∀ a, TABLE ≤ a → a < PROGRAMS → memOf s a = (image font ps).getD (a - START) 0 := fun a a1 a2 => by
    unfold memOf; rw [if_pos (by simp only [LIMIT]; gap), E.data a a1 a2, Option.getD_some]
  have sl : ∀ (l : List UInt8) a, TABLE ≤ a → a + l.length ≤ PROGRAMS → (∀ i < l.length, (image font ps).getD (a - START + i) 0 = l.getD i 0) → Base.slice (memOf s) a l.length = l := fun l a a1 a2 g => by
    refine List.ext_getElem (by simp [Base.slice]) fun i i1 i2 => ?_
    simp only [Base.slice, List.getElem_map, List.getElem_range]; rw [md _ (by omega) (by omega), show a + i - START = a - START + i by gap, g i i2]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2]
  have fl : ((spots PROGRAMS ps).flatMap Code.le8).length = 8 * MANY := by rw [flat8, spots_len, n]
  have tb : ∀ k (q : k < MANY), Base.slice (memOf s) (TABLE + 8 * k) 8 = Code.le8 ((spots PROGRAMS ps).getD k 0) := fun k q => by
    refine sl (Code.le8 _) _ (by omega) (by rw [le8_len]; gap) fun i i1 => ?_
    rw [le8_len] at i1; rw [show TABLE + 8 * k - START + i = TABLE - START + (8 * k + i) by gap, in_tables h (by omega)]; unfold tables
    rw [get_left (by rw [pad_len _ _ (by rw [fl]; decide), g10]; omega), get_pad (by rw [fl]; omega)]; exact flat_at _ k i i1 (by rw [spots_len, n]; exact q)
  have tf : Base.slice (memOf s) (TABLE + 2040) 8 = Code.le8 font.length := by
    refine sl (Code.le8 _) _ (by omega) (by rw [le8_len]; gap) fun i i1 => ?_
    rw [le8_len] at i1; rw [show TABLE + 2040 - START + i = TABLE - START + (2040 + i) by gap, in_tables h (by omega)]; unfold tables
    rw [get_right (pad_len _ _ (by rw [fl]; decide)) (by rw [g10]; omega), g10, Nat.add_sub_cancel_left]
  have lt : ∀ m, m < 2 ^ 63 → ∀ b, Base.slice (memOf s) b 8 = Code.le8 m → ld8 (memOf s) b = UInt64.ofNat m := fun m hm b q => by
    unfold ld8; rw [q]; refine congrArg _ ?_; simp [Base.nat8, Base.nat4, Code.le8, Code.le4]; omega
  refine ⟨⟨fun x hx i hi => ?_, E.own⟩, ⟨made, fun k q => by funext x; exact if_pos q, fun k q x => if_neg (by omega), fun k q => ?_, fun k q => ?_, fun k q i hi => ?_⟩, E.away, E.first, ⟨E.add, E.boot, E.gate, E.system, E.copy, fun k q => ?_, ?_, h.small, ?_, ?_, ?_⟩⟩
  · obtain ⟨q1, q2, q3⟩ := place_bytes prog START (assemble (start ++ base)) all_bytes x hx
    have l1 : x.1 + i < 2 ^ 64 := Nat.lt_of_lt_of_le (show x.1 + i < TABLE by gap) (by decide)
    rw [add_off, E.code _ l1 (.inl (by omega)), show x.1 + i - START = x.1 - START + i by omega, in_base h (by omega), q3 i hi]
  · have := in_program h (k := k) (by omega); show PROGRAMS ≤ (UInt64.ofNat _).toNat ∧ (UInt64.ofNat _).toNat % 4 = 0; rw [sp k q]; exact ⟨this.1, by omega⟩
  · have := in_program h (k := k) (by omega); show (UInt64.ofNat _).toNat + _ ≤ _; rw [sp k q, ← same k (by omega)]; exact this.2.2.1
  · have w := in_program h (k := k) (by omega); have e := same k (by omega)
    have l1 : spot ps k + i < 2 ^ 64 := Nat.lt_of_lt_of_le (show spot ps k + i < Code.W by rw [e] at w; omega) (by decide)
    show s.code (UInt64.ofNat (spot ps k) + _) = _
    rw [add_off, E.code _ l1 (.inr ⟨k, by omega, by omega, by rw [e]; omega⟩), show spot ps k + i - START = spot ps k - START + i by gap, w.2.2.2 i (by rw [e]; exact hi)]
    simp [List.getD_eq_getElem?_getD, e, List.getElem?_eq_getElem hi]
  · have w := in_program h (k := k) (by omega)
    refine lt _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) w.2.2.1) (by decide)) _ ((tb k (by omega)).trans rfl)
  · exact lt _ (Nat.lt_of_le_of_lt h.small (by decide)) _ tf
  · refine sl font FONTS (by decide) (by have := h.small; gap) fun i q => in_font h q
  · refine sl BLOCK_IO BLOCKS (by decide) (by decide) fun i q => ?_
    have q : i < 16 := q; rw [in_phrases h (Nat.lt_of_lt_of_le q (by decide))]; revert i; decide
  · refine sl GRAPHICS_OUTPUT GRAPHICS (by decide) (by decide) fun i q => ?_
    have q : i < 16 := q; rw [show GRAPHICS - START + i = BLOCKS - START + (16 + i) by have : GRAPHICS - START = 10256 := rfl; gap, in_phrases h (Nat.lt_of_lt_of_le (Nat.add_lt_add_left q 16) (by decide))]; revert i; decide
/-- **all that is assumed, in one list.** `F`: the firmware; its answers are assumed in `Gate`, one for each call.
`sector`: what is on the disks; `w`, `h`, `font`: the letters; `ps`: the programs' code, from which `image` makes the bytes in the .efi; `src`: their texts; `s`: the processor and the memory when start/entry.S jumps to the first byte of the image -/
structure Assumed (F : Firm) (sector : Nat → Nat → List UInt8) (w h : UInt8) (font : List UInt8) (ps : List (List UInt8)) (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) (s : X86KState) : Prop where
  /-- the firmware: WaitForEvent is not at the address of another function -/
  apart : F.Apart
  /-- the disks: a read gives as many bytes as were wanted, and the same ones each time, or fails -/
  disks : Disks F sector
  /-- the letters: 95 of them, each with `h` rows of `w` points; and all fits into the image. start/base.lean asserts it -/
  letters : font.length = 95 * w.toNat * h.toNat
  fits : Fits (w :: h :: font) ps
  /-- the code is what nano's compiler, as a function in Lean, makes of the texts: nano's compiled compiler has made it, which is only tested -/
  made : ∀ k < MANY, compileNanoX86 (SrcC.mk (src k)) = some (comp k)
  same : ∀ k (q : k < ps.length), ps[k] = (comp k).code
  /-- what the texts mean -/
  meant : Meant src comp
  /-- start/entry.S -/
  entered : Entered F (w :: h :: font) ps s
/-- **The screen can be trusted.** The processor is Kraken's model of x86-64, the bytes are those of `image`. From the start, whatever the firmware answers as `Gate` allows, after any number `n` of steps below 2 ^ 55: each picture that was on the screen when the machine waited for a key is the right one for the disks and the keys before it; and the machine has touched no memory that is not its own, and has not faulted -/
theorem trusted_screen {F sector w h font ps src comp s a n r} (A : Assumed F sector w h font ps src comp s) (hn : n < 2 ^ 55) (S : Steps F n ⟨s, a, []⟩ r) :
    Good' F (progs src comp ps) (display F w h font) (devices F sector) r.seen ∧ Alive F r :=
  right_screen A.apart A.disks (begin_of A.fits A.made A.same A.entered) A.meant A.letters A.fits.small hn S
theorem code_stays {F : Firm} {n : Nat} {a b : Real} (S : Steps F n a b) : b.cpu.code = a.cpu.code := by
  induction S with
  | none => rfl
  | more x _ ih => rw [ih]; cases x with | instr e => exact runs_code (runs_one e) | gate _ G => exact G.code
/-- **It goes on.** With a firmware that is `Able` (the three questions of the start are answered without an error; 1 to 4000 disks; the screen not over the base's bounds) and a screen that `Suits` (the condition of `Drive.screen`): from every state that the machine can come to, however many steps that took, it comes to its next wait for a key and back from it, after finitely many steps, whatever the firmware answers as `Gate` allows. `Goes` is an inductive definition, so there is no endless way around it. That each call comes back is in `Goes`: it speaks of what is after the answer. (For the first 2 ^ 44 keys) -/
theorem goes_on {F sector w h font ps src comp s a k r} (A : Assumed F sector w h font ps src comp s) (able : F.Able) (U : Suits (display F w h font)) (S : Steps F k ⟨s, a, []⟩ r) (few : r.seen.length < 2 ^ 44) :
    Goes F (fun _ => True) (fun r' => r'.seen.length = r.seen.length + 1) r :=
  have B := begin_of A.fits A.made A.same A.entered
  (keys_come (n := r.seen.length + 1) A.apart A.disks B A.meant A.letters A.fits.small able U few).after B.gate rfl S (Nat.lt_succ_self _)
/-- **so it never stops by itself**: it is not at the STOP of the base, a jump to itself behind the word STOP (label 215) -/
theorem never_stops {F sector w h font ps src comp s a k r} (A : Assumed F sector w h font ps src comp s) (able : F.Able) (U : Suits (display F w h font)) (S : Steps F k ⟨s, a, []⟩ r) (few : r.seen.length < 2 ^ 44) (c : Cpu) : ¬ Is r.cpu (behind 215) c := fun h => by
  have := stop_ends (begin_of A.fits A.made A.same A.entered).gate (goes_on A able U S few) c h (code_stays S); omega
/-- **the same, said of a run `f`** that goes on, step by step, at least until the machine is back from its `n`-th wait: that comes -/
theorem each_key {F sector w h font ps src comp s a n} (A : Assumed F sector w h font ps src comp s) (able : F.Able) (U : Suits (display F w h font)) (hn : n ≤ 2 ^ 44)
    (f : Nat → Real) (f0 : f 0 = ⟨s, a, []⟩) (run : ∀ i, (f i).seen.length < n → Next F (f i) (f (i + 1))) : ∃ i, (f i).seen.length = n := by
  have B := begin_of A.fits A.made A.same A.entered
  have g := keys_come (a := a) A.apart A.disks B A.meant A.letters A.fits.small able U hn
  have go : ∀ {r}, Goes F (fun _ => True) (fun r => r.seen.length = n) r → r.cpu.code = s.code → r.seen.length ≤ n → ∀ i, f i = r → ∃ i, (f i).seen.length = n := by
    intro r g; induction g with
    | here q => exact fun _ _ i e => ⟨i, by rw [e]; exact q⟩
    | @instr s1 s2 a t e _ ih =>
      intro hc hl i h; by_cases q : t.length = n
      · exact ⟨i, by rw [h]; exact q⟩
      have N := run i (by rw [h]; show t.length < n; have : t.length ≤ n := hl; omega); rw [h] at N
      generalize hr : f (i + 1) = r at N; cases N with
      | instr e' => cases e.symm.trans e'; exact ih ((runs_code (runs_one e)).trans hc) hl _ hr
      | gate e' _ => have := no_step (s := s1) (by rw [e']; simp only at hc; rw [hc]; exact B.gate); rw [this] at e; cases e
    | @gate s1 a t e _ q _ ih =>
      intro hc hl i h; by_cases q : t.length = n
      · exact ⟨i, by rw [h]; exact q⟩
      have N := run i (by rw [h]; show t.length < n; have : t.length ≤ n := hl; omega); rw [h] at N
      generalize hr : f (i + 1) = r at N; cases N with
      | instr e' => have := no_step (s := s1) (by rw [e]; simp only at hc; rw [hc]; exact B.gate); rw [this] at e'; cases e'
      | gate _ G => exact ih _ _ G (G.code.trans hc) (by have : t.length ≤ n := hl; split; (show t.length + 1 ≤ n; omega); exact this) _ hr
  exact go g rfl (Nat.zero_le _) 0 f0
/-- the nine functions of the firmware, by where their addresses stand in its tables (UEFI 2.10, 4.4, 12.3, 12.4 and 13.9) -/
def Nine (F : Firm) (f : UInt64) : Prop :=
  f = F.copy ∨ f = F.fn 256 ∨ f = F.fn 312 ∨ f = F.fn 152 ∨ f = F.fn 320 ∨ f = F.fn 96 ∨ f = F.w8 (F.input + 8) ∨ f = F.w8 (F.output + 8) ∨ ∃ i < F.devs, f = F.reads i
/-- WriteBlocks of device `i`: the entry behind ReadBlocks -/
def writes (F : Firm) (i : Nat) : UInt64 := F.w8 (F.block i + 32)
/-- **No disk is written.** After any number of steps, whatever the keys and the disks are, the machine is in one of two states:
* the next instruction is one of the image, and Kraken has a step for it: so it touches no memory but its own, and it is no instruction for a port, as Kraken has none;
* it calls the firmware through the gate, for one of the things in `Asks`: one of nine functions, and of those for a disk only ReadBlocks.
And no such call goes to WriteBlocks of any device, if the firmware does not have it at the address of one of the nine -/
theorem never_written {F sector w h font ps src comp s a n r} (A : Assumed F sector w h font ps src comp s) (hn : n < 2 ^ 55) (S : Steps F n ⟨s, a, []⟩ r) :
    ((∃ s', x86K.step r.cpu = some s') ∧ InCode ps (UInt64.ofBitVec r.cpu.core.pc.toBitVec).toNat) ∨
    (UInt64.ofBitVec r.cpu.core.pc.toBitVec = F.gate ∧ Asks F (cpuOf r.cpu) ∧ Nine F (rg r.cpu.core.data 0) ∧ ∀ i, ¬ Nine F (writes F i) → rg r.cpu.core.data 0 ≠ writes F i) := by
  rcases (trusted_screen A hn S).2 with ⟨s', e⟩ | ⟨g, q⟩
  · refine .inl ⟨⟨s', e⟩, A.entered.only _ fun z => ?_⟩
    rw [← code_stays S] at z; rw [no_step z] at e; cases e
  · have nine : Nine F (rg r.cpu.core.data 0) := by
      cases q with
      | look _ _ h => exact .inl h
      | draw _ _ _ h => exact .inl h
      | dog h => exact .inr (.inl h)
      | devs _ _ h => exact .inr (.inr (.inl h))
      | open' _ _ h => exact .inr (.inr (.inr (.inl h)))
      | shows _ h => exact .inr (.inr (.inr (.inr (.inl h))))
      | wait _ _ h => exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      | key _ h => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      | say h => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
      | read i _ _ l h => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, l, h⟩)))))))
    exact .inr ⟨g, q, nine, fun i z e => z (e ▸ nine)⟩
end Bytes
