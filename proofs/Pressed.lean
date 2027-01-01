-- SPDX-License-Identifier: GPL-2.0-only
import Disks
/-! # The records for the keyboard and the screen: 5, 12 and 8
Which key it is, and what stands on the screen, is not said: `Obey` does not speak of it. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [F : Firm] [S : Scope] [Z : Hist]
def keyCode : List Ins := List.flatten [Code.real 2 (Code.V + 64), Code.real 8 (Code.V + 96), [.num 1 1, .ld 0 11 4192, .adr 15 210, .ld 14 11 32]]
def pollCode : List Ins := List.flatten [Code.real 2 (Code.V + 104), [.ld 1 11 72, .ld 0 11 56, .adr 15 211, .ld 14 11 32]]
def code211 : List Ins := List.flatten [Code.vars, [.ld 1 11 104, .shl 1 32, .shr 1 48, .cmpi 0 0, .jcc equal Code.look, .num 1 0, .lab Code.look, .num 3 (Code.W + 0x1200010), .st 3 0 1, .jmp Code.loop]]
def printCode : List Ins := [.cmpi 8 Code.OWN, .jcc atLeast Code.stop, .st 11 184 8, .mov 2 1, .ld 1 11 88, .ld 0 11 120, .adr 15 212, .ld 14 11 32]
def code212 : List Ins := List.flatten [Code.vars, [.ld 2 11 184, .num 0 Code.W, .add 2 0, .ld 0 11 16, .add 2 0, .ld 1 11 88, .ld 0 11 80, .adr 15 213, .ld 14 11 32]]
def code213 : List Ins := List.flatten [Code.vars, [.jmp Code.loop]]
theorem at_key : behind Code.key = keyCode ++ (.jr 14 :: (.lab 210 :: behind 210)) := by decide +kernel
theorem at_210 : behind 210 = Code.vars ++ (.lab Code.poll :: behind Code.poll) := by decide +kernel
theorem at_poll : behind Code.poll = pollCode ++ (.jr 14 :: (.lab 211 :: behind 211)) := by decide +kernel
theorem at_211 : behind 211 = code211 ++ (behind 211).drop code211.length := by decide +kernel
def lookCode : List Ins := [.num 3 (Code.W + 0x1200010), .st 3 0 1, .jmp Code.loop]
theorem at_look : behind Code.look = lookCode ++ (behind Code.look).drop lookCode.length := by decide +kernel
theorem at_print : behind Code.print = printCode ++ (.jr 14 :: (.lab 212 :: behind 212)) := by decide +kernel
theorem at_212 : behind 212 = code212 ++ (.jr 14 :: (.lab 213 :: behind 213)) := by decide +kernel
theorem at_213 : behind 213 = code213 ++ (behind 213).drop code213.length := by decide +kernel
/-- of the base's memory only the places for the event and the key have changed -/
def Same (m m' : Mem) : Prop := ∀ (a : Nat), (a < Code.V + 96 ∨ Code.V + 112 ≤ a) → m' a = m a
theorem Same.home {m m' : Mem} (h : Same m m') (H : Home m) : Home m' := H.keep fun a ha => h a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
variable {r : List UInt8} {p : Nat} {m : Mem} {d : Disks} {c : Cpu}
/-- the letter, as the base cuts it out -/
theorem letter_cut (c : Cpu) : ((ld8 c.mem 2159018088 <<< 32) >>> 48).toNat = (c.mem (Code.V + 106)).toNat + 256 * (c.mem (Code.V + 107)).toNat := by
  have b : ∀ (a : Nat), (c.mem a).toNat < 256 := fun a => (c.mem a).toNat_lt
  have b0 := b 2159018088; have b1 := b 2159018089; have b2 := b 2159018090; have b3 := b 2159018091; have b4 := b 2159018092; have b5 := b 2159018093; have b6 := b 2159018094; have b7 := b 2159018095
  have e : (ld8 c.mem 2159018088).toNat = (c.mem 2159018088).toNat + 256 * (c.mem 2159018089).toNat + 65536 * (c.mem 2159018090).toNat + 16777216 * (c.mem 2159018091).toNat + 4294967296 * ((c.mem 2159018092).toNat + 256 * (c.mem 2159018093).toNat + 65536 * (c.mem 2159018094).toNat + 16777216 * (c.mem 2159018095).toNat) := by
    unfold ld8; rw [UInt64.toNat_ofNat']; simp [nat8, nat4, slice, List.range_succ]; omega
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, e]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]; nums; omega
/-- cell 2 -/
theorem cell_two (m0 : Mem) (x : UInt64) : Sys.n8 (view (write m0 2401239056 (word x))) (Sys.CEL + 16) = x.toNat := by
  have h := congrArg UInt64.toNat (ld_same m0 2401239056 x); rw [← h]; generalize write m0 2401239056 (word x) = m
  have b : ∀ (a : Nat), (m a).toNat < 256 := fun a => (m a).toNat_lt
  have b0 := b 2401239056; have b1 := b 2401239057; have b2 := b 2401239058; have b3 := b 2401239059; have b4 := b 2401239060; have b5 := b 2401239061; have b6 := b 2401239062; have b7 := b 2401239063
  have w : Code.W + (Sys.CEL + 16) = 2401239056 := by decide
  unfold ld8 Sys.n8 view; simp only [← Nat.add_assoc] at w ⊢; rw [w]; rw [UInt64.toNat_ofNat']; simp [nat8, nat4, slice, List.range_succ]; omega
/-- what a record of kind 5 or 18 has left in cell 2 is a key that the firmware has reported -/
def Came [Z : Hist] (r : List UInt8) (m' : Mem) : Prop := 16 ≤ r.length → (nat4 r 12 = 5 → Z.press (Sys.n8 (view m') (Sys.CEL + 16))) ∧ (nat4 r 12 = 18 → Z.key (Sys.n8 (view m') (Sys.CEL + 16)))
/-- the look for a key: 12, and the second half of 5 -/
theorem poll_ok {c1 : Cpu} (A : At (r.drop 16) (p + 16) c) (M : view c.mem = view m) (H : Home c.mem) (k : nat4 r 12 = 5 ∨ nat4 r 12 = 12) (h : Same c.mem c1.mem) (g11 : c1.reg 11 = 2159017984) : Flow (fun d' l' c' => (Asked r p m d d' l' c') ∧ (Came r c'.mem)) d (behind Code.poll) c1 := by
  have H1 := h.home H; have ad := H1.add; have gt := H1.gate; have ks := H1.keys; have st := H1.stroke; nums at ad gt ks st
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 211 :: behind 211)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 211) ∧ (c2.reg 0 = F.stroke) ∧ (c2.reg 1 = F.keys) ∧ (c2.reg 2 = UInt64.ofNat (Code.V + 104) + F.add) ∧ (c2.mem = c1.mem)) ?_ ?_
  · rw [at_poll]; apply does; unfold pollCode Code.real; walk [g11, ad, gt, ks, st]; exact .now ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro l c2 ⟨rfl, g14, g15, g0, g1, g2, m2⟩
    refine .call g14 g15 (by decide +kernel) (.stroke g0 g1 g2) ⟨fun e => absurd e (by rw [g15]; decide +kernel), fun e => absurd (g15.symm.trans e) (by decide +kernel), fun _ => ⟨g0, g1, g2⟩⟩ fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.stroke g0 g1 g2
    have h3 : Same c.mem c3.mem := fun a ha => by rw [m3 a (by omega), m2]; exact h a ha
    have pr := R.press g15
    have fin : ∀ (c4 : Cpu) (x : UInt64), x.toNat = letterOf c3 → c4.mem = write c3.mem 2401239056 (word x) → Leads (fun l' c' => (Asked r p m d' d' l' c') ∧ (Came r c'.mem)) (behind Code.loop) c4 := fun c4 x hx m4 => by
      have fr : ∀ (a : Nat), (a < Code.V + 96 ∨ (Code.V + 112 ≤ a ∧ a < Code.W + 0x1200010) ∨ Code.W + 0x1200018 ≤ a) → c4.mem a = c.mem a := fun a ha => by nums at ha; rw [m4, write_off _ _ _ _ (by rw [word_len]; omega)]; exact h3 a (by nums; omega)
      refine .now ⟨.inr (.inr ⟨rfl, ?_, H.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega), fun x => .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, rfl, rfl, fun i hi => ?_⟩))))), fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩), fun _ => ⟨fun _ => by rw [m4, cell_two, hx]; exact pr, fun e => by omega⟩⟩
      · exact A.spared fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega)
      · show c4.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.CEL at hi; exact fr _ (by nums; omega)
    refine .code (U := fun l' c' => (Asked r p m d' d' l' c') ∧ (Came r c'.mem)) ?_ fun _ _ h => .now h
    rcases Classical.em (c3.reg 0 = 0) with z | z
    · rw [at_211]; apply does; unfold code211; walk [z]
      refine ⟨by decide +kernel, ?_⟩; rw [at_look]; apply does; unfold lookCode; walk []; exact ⟨by decide +kernel, fin _ _ ((letter_cut c3).trans (if_pos z).symm) rfl⟩
    · rw [at_211]; apply does; unfold code211; walk [z]; exact ⟨by decide +kernel, fin _ _ (if_neg z).symm rfl⟩
/-- **which key it is**: the firmware's call for a key has come back with 0, and has left the key, as UEFI says, in 4 bytes: first the code for keys without a letter, then the letter. The letter goes into cell 2 of `sys`; if the call did not come back with 0, a 0 -/
theorem key_there (c : Cpu) : Leads (fun l c' => (l = behind Code.loop) ∧ (Sys.n8 (view c'.mem) (Sys.CEL + 16) = if c.reg 0 = 0 then (c.mem (Code.V + 106)).toNat + 256 * (c.mem (Code.V + 107)).toNat else 0)) (behind 211) c := by
  have lets := letter_cut c
  have get := cell_two c.mem
  rcases Classical.em (c.reg 0 = 0) with z | z
  · rw [if_pos z, at_211]; apply does; unfold code211; walk [z]
    refine ⟨by decide +kernel, ?_⟩; rw [at_look]; apply does; unfold lookCode; walk []; exact ⟨by decide +kernel, .now ⟨rfl, (get _).trans lets⟩⟩
  · rw [if_neg z, at_211]; apply does; unfold code211; walk [z]; exact ⟨by decide +kernel, .now ⟨rfl, get _⟩⟩
theorem key_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 5) : Flow (fun d' l' c' => (Asked r p m d d' l' c') ∧ (Came r c'.mem)) d (behind Code.key) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have ad := H.add; have gt := H.gate; have wt := H.wait; nums at ad gt wt
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 210 :: behind 210)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 210) ∧ (c2.reg 0 = F.wait) ∧ (c2.reg 1 = 1) ∧ (c2.reg 2 = UInt64.ofNat (Code.V + 64) + F.add) ∧ (c2.reg 8 = UInt64.ofNat (Code.V + 96) + F.add) ∧ (c2.mem = c.mem)) ?_ ?_
  · rw [at_key]; apply does; unfold keyCode Code.real; walk [ba, ad, gt, wt]; exact .now ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro l c2 ⟨rfl, g14, g15, g0, g1, g2, g8, m2⟩
    refine .call g14 g15 (by decide +kernel) (.wait g0 g1 g2 g8) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.wait g0 g8
    refine .code (U := fun l c4 => (l = behind Code.poll) ∧ (c4.reg 11 = 2159017984) ∧ (c4.mem = c3.mem)) ?_ ?_
    · rw [at_210]; apply does; walk []; exact .through (l := [.lab Code.poll]) rfl (.now ⟨rfl, rfl, rfl⟩)
    · rintro l c4 ⟨rfl, g11, m4⟩
      exact poll_ok h.at' h.mem H (.inl k) (fun a ha => by rw [m4, m3 a (by omega), m2]) g11
def napCode : List Ins := [.cmpi 8 0, .jcc equal 271, .num 1 50000, .ld 0 11 4344, .adr 15 269, .ld 14 11 32]
def seekCode : List Ins := List.flatten [Code.real 2 (Code.V + 104), [.ld 1 11 72, .ld 0 11 56, .adr 15 270, .ld 14 11 32]]
def code270 : List Ins := List.flatten [Code.vars, [.ld 1 11 104, .shl 1 32, .shr 1 32, .cmpi 0 0, .jcc equal Code.look, .num 1 0, .jmp Code.look]]
theorem at_nap : behind Code.nap = napCode ++ (.jr 14 :: (.lab 269 :: behind 269)) := by decide +kernel
theorem at_269 : behind 269 = Code.vars ++ (.lab 271 :: behind 271) := by decide +kernel
theorem at_271 : behind 271 = seekCode ++ (.jr 14 :: (.lab 270 :: behind 270)) := by decide +kernel
theorem at_270 : behind 270 = code270 ++ (behind 270).drop code270.length := by decide +kernel
/-- all 4 bytes -/
theorem stroke_cut (c : Cpu) : ((ld8 c.mem 2159018088 <<< 32) >>> 32).toNat = (c.mem (Code.V + 104)).toNat + 256 * (c.mem (Code.V + 105)).toNat + 65536 * ((c.mem (Code.V + 106)).toNat + 256 * (c.mem (Code.V + 107)).toNat) := by
  have b : ∀ (a : Nat), (c.mem a).toNat < 256 := fun a => (c.mem a).toNat_lt
  have b0 := b 2159018088; have b1 := b 2159018089; have b2 := b 2159018090; have b3 := b 2159018091; have b4 := b 2159018092; have b5 := b 2159018093; have b6 := b 2159018094; have b7 := b 2159018095
  have e : (ld8 c.mem 2159018088).toNat = (c.mem 2159018088).toNat + 256 * (c.mem 2159018089).toNat + 65536 * (c.mem 2159018090).toNat + 16777216 * (c.mem 2159018091).toNat + 4294967296 * ((c.mem 2159018092).toNat + 256 * (c.mem 2159018093).toNat + 65536 * (c.mem 2159018094).toNat + 16777216 * (c.mem 2159018095).toNat) := by
    unfold ld8; rw [UInt64.toNat_ofNat']; simp [nat8, nat4, slice, List.range_succ]; omega
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, e]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]; nums; omega
/-- the second half of 18: the look -/
theorem seek_ok {c1 : Cpu} (A : At (r.drop 16) (p + 16) c) (M : view c.mem = view m) (H : Home c.mem) (k : nat4 r 12 = 18) (h : Same c.mem c1.mem) (g11 : c1.reg 11 = 2159017984) : Flow (fun d' l' c' => (Asked r p m d d' l' c') ∧ (Came r c'.mem)) d (behind 271) c1 := by
  have H1 := h.home H; have ad := H1.add; have gt := H1.gate; have ks := H1.keys; have st := H1.stroke; nums at ad gt ks st
  refine .code (U := fun l c2 => (l = .jr 14 :: (.lab 270 :: behind 270)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 270) ∧ (c2.reg 0 = F.stroke) ∧ (c2.reg 1 = F.keys) ∧ (c2.reg 2 = UInt64.ofNat (Code.V + 104) + F.add) ∧ (c2.mem = c1.mem)) ?_ ?_
  · rw [at_271]; apply does; unfold seekCode Code.real; walk [g11, ad, gt, ks, st]; exact .now ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro l c2 ⟨rfl, g14, g15, g0, g1, g2, m2⟩
    refine .call g14 g15 (by decide +kernel) (.stroke g0 g1 g2) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.stroke g0 g1 g2
    have h3 : Same c.mem c3.mem := fun a ha => by rw [m3 a (by omega), m2]; exact h a ha
    have pr := R.key g15
    have fin : ∀ (c4 : Cpu) (x : UInt64), x.toNat = strokeOf c3 → c4.mem = write c3.mem 2401239056 (word x) → Leads (fun l' c' => (Asked r p m d' d' l' c') ∧ (Came r c'.mem)) (behind Code.loop) c4 := fun c4 x hx m4 => by
      have fr : ∀ (a : Nat), (a < Code.V + 96 ∨ (Code.V + 112 ≤ a ∧ a < Code.W + 0x1200010) ∨ Code.W + 0x1200018 ≤ a) → c4.mem a = c.mem a := fun a ha => by nums at ha; rw [m4, write_off _ _ _ _ (by rw [word_len]; omega)]; exact h3 a (by nums; omega)
      refine .now ⟨.inr (.inr ⟨rfl, ?_, H.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega), fun x => .inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inr k), rfl, rfl, fun i hi => ?_⟩))))), fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩), fun _ => ⟨fun e => by omega, fun _ => by rw [m4, cell_two, hx]; exact pr⟩⟩
      · exact A.spared fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega)
      · show c4.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.CEL at hi; exact fr _ (by nums; omega)
    refine .code (U := fun l' c' => (Asked r p m d' d' l' c') ∧ (Came r c'.mem)) ?_ fun _ _ h => .now h
    rcases Classical.em (c3.reg 0 = 0) with z | z
    · rw [at_270]; apply does; unfold code270; walk [z]
      refine ⟨by decide +kernel, ?_⟩; rw [at_look]; apply does; unfold lookCode; walk []; exact ⟨by decide +kernel, fin _ _ ((stroke_cut c3).trans (if_pos z).symm) rfl⟩
    · rw [at_270]; apply does; unfold code270; walk [z]
      refine ⟨by decide +kernel, ?_⟩; rw [at_look]; apply does; unfold lookCode; walk []; exact ⟨by decide +kernel, fin _ _ (if_neg z).symm rfl⟩
/-- **record 18**: 50 ms pass, or none if a is 0; then the look. `Obey` says of it what it says of 12 -/
theorem nap_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 18) : Flow (fun d' l' c' => (Asked r p m d d' l' c') ∧ (Came r c'.mem)) d (behind Code.nap) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have gt := H.gate; have sl := H.stall; nums at gt sl
  refine .code (U := fun l c2 => ((l = behind 271) ∧ (c2.reg 11 = 2159017984) ∧ (c2.mem = c.mem)) ∨ ((l = .jr 14 :: (.lab 269 :: behind 269)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 269) ∧ (c2.reg 0 = F.stall) ∧ (c2.reg 1 = 50000) ∧ (c2.mem = c.mem))) ?_ ?_
  · rw [at_nap]; apply does; unfold napCode
    rcases Classical.em (c.reg 8 = 0) with z | z
    · walk [ba, z]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, ba, rfl⟩)⟩
    · walk [ba, z, gt, sl]; exact .now (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · rintro l c2 (⟨rfl, g11, m2⟩ | ⟨rfl, g14, g15, g0, g1, m2⟩)
    · exact seek_ok h.at' h.mem H k (fun a _ => by rw [m2]) g11
    · refine .call g14 g15 (by decide +kernel) (.stall g0 g1) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
      obtain ⟨rfl, m3⟩ := R.stall g0 g1
      refine .code (U := fun l c4 => (l = behind 271) ∧ (c4.reg 11 = 2159017984) ∧ (c4.mem = c3.mem)) ?_ ?_
      · rw [at_269]; apply does; walk []; exact .through (l := [.lab 271]) rfl (.now ⟨rfl, rfl, rfl⟩)
      · rintro l c4 ⟨rfl, g11, m4⟩
        exact seek_ok h.at' h.mem H k (fun a _ => by rw [m4, m3, m2]) g11
/-- **record 8**: text on the screen; the memory of `sys` and the disks stay as they are -/
theorem print_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 8) : Flow (Asked r p m d) d (behind Code.print) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have ad := H.add; have gt := H.gate; have tx := H.text; have sa := H.say; have co := H.colour; nums at ad gt tx sa co
  refine .code (U := fun l c2 => ((l = behind Code.stop) ∧ (c2.mem = c.mem) ∧ (Code.OWN < nat4 r 0 + 1)) ∨ ((l = .jr 14 :: (.lab 212 :: behind 212)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 212) ∧ (c2.reg 0 = F.colour) ∧ (c2.reg 1 = F.text) ∧ (∀ (a : Nat), (a < Code.V + 184 ∨ Code.V + 192 ≤ a) → c2.mem a = c.mem a))) ?_ ?_
  · rw [at_print]; apply does; unfold printCode Code.OWN
    rcases Classical.em (33554432 ≤ c.reg 8) with lt | lt
    · have no := UInt64.le_iff_toNat_le.1 lt; rw [h.a] at no; simp only [UInt64.reduceToNat] at no
      walk [ba, lt]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, rfl, by omega⟩)⟩
    · walk [ba, lt, ad, gt, tx, co]; exact .now (.inr ⟨rfl, rfl, rfl, rfl, rfl, fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)⟩)
  · intro l c2 u; rcases u with ⟨u, e, no⟩ | ⟨rfl, g14, g15, g0, g1, m2⟩
    · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, .inr (.inr (.inr (.inl ⟨k, by omega⟩)))⟩)
    refine .call g14 g15 (by decide +kernel) (.colour g0 g1) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.colour g0 g1
    have H3 : Home c3.mem := H.keep fun a ha => by rw [m3]; exact m2 a (by rw [num_DEV] at ha; nums at ha ⊢; omega)
    have ad := H3.add; have gt := H3.gate; have tx := H3.text; have sa := H3.say; nums at ad gt tx sa
    refine .code (U := fun l c4 => (l = .jr 14 :: (.lab 213 :: behind 213)) ∧ (c4.reg 14 = F.gate) ∧ (c4.reg 15 = place 213) ∧ (c4.reg 0 = F.say) ∧ (c4.reg 1 = F.text) ∧ (c4.mem = c3.mem)) ?_ ?_
    · rw [at_212]; apply does; unfold code212; walk [ad, gt, tx, sa]; exact .now ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rintro l c4 ⟨rfl, g14, g15, g0, g1, m4⟩
      refine .call g14 g15 (by decide +kernel) (.say g0 g1) (puts_no g15 (by decide +kernel)) fun _ le d'' c5 R => ?_
      obtain ⟨rfl, m5⟩ := R.say g0 g1
      have fr : ∀ (a : Nat), (a < Code.V + 184 ∨ Code.V + 192 ≤ a) → c5.mem a = c.mem a := fun a ha => by rw [m5, m4, m3]; exact m2 a ha
      refine .code (U := Asked r p m d'' d'') ?_ fun _ _ h => .now h
      rw [at_213]; apply does; unfold code213; walk []
      refine ⟨by decide +kernel, .now (.inr (.inr ⟨rfl, ?_, ?_, fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl k, ?_⟩))))))), fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩))⟩
      · exact h.at'.spared fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega)
      · exact H.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
      · congr 1; rw [← h.mem]; funext i; exact fr _ (by nums; omega)
/-! ## 10: an interrupt that came in ring 3 is given to the firmware -/
def forwardCode : List Ins := [.cmpi 8 256, .jcc atLeast Code.stop, .shl 8 2, .ld 0 11 112, .add 0 8, .lea 0 0 0x5800, .adr 15 214, .ld 14 11 32]
def code214 : List Ins := List.flatten [Code.vars, [.jmp Code.loop]]
theorem at_forward : behind Code.forward = forwardCode ++ (.jr 14 :: (.lab 214 :: behind 214)) := by decide +kernel
theorem at_214 : behind 214 = code214 ++ (behind 214).drop code214.length := by decide +kernel
/-- **record 10**: it is a number below 256, or the machine stops; nothing changes -/
theorem forward_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 10) : Flow (Asked r p m d) d (behind Code.forward) c := by
  have ba : c.reg 11 = 2159017984 := h.base
  have gt := H.gate; have bo := H.boss; nums at gt bo; have a := h.a
  refine .code (U := fun l c2 => ((l = behind Code.stop) ∧ (c2.mem = c.mem) ∧ (256 < nat4 r 0 + 1)) ∨ ((l = .jr 14 :: (.lab 214 :: behind 214)) ∧ (nat4 r 0 < 256) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 214) ∧ (c2.reg 0 = F.boss + UInt64.ofNat (4 * nat4 r 0) + 0x5800) ∧ (c2.mem = c.mem))) ?_ ?_
  · rw [at_forward]; apply does; unfold forwardCode
    rcases Classical.em (256 ≤ c.reg 8) with lt | lt
    · have no := UInt64.le_iff_toNat_le.1 lt; rw [a] at no; simp only [UInt64.reduceToNat] at no
      walk [ba, lt]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, rfl, by omega⟩)⟩
    · have l2 : nat4 r 0 < 256 := by have := mt UInt64.le_iff_toNat_le.2 lt; rw [a] at this; simp at this; omega
      have e : c.reg 8 <<< 2 = UInt64.ofNat (4 * nat4 r 0) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, UInt64.toNat_ofNat']; omega)
      walk [ba, lt, gt, bo, e]; exact .now (.inr ⟨rfl, l2, rfl, rfl, by simp, rfl⟩)
  · intro l c2 u; rcases u with ⟨u, e, no⟩ | ⟨rfl, l2, g14, g15, g0, m2⟩
    · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, .inr (.inr (.inr (.inr ⟨k, by omega⟩)))⟩)
    refine .call g14 g15 (by decide +kernel) (.forward _ l2 g0) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.forward _ l2 g0
    refine .code (U := Asked r p m d' d') ?_ fun _ _ h => .now h
    rw [at_214]; apply does; unfold code214; walk []
    have e : c3.mem = c.mem := m3.trans m2
    refine ⟨by decide +kernel, .now (.inr (.inr ⟨rfl, h.at'.spared fun a _ => congrFun e a, H.keep fun a _ => congrFun e a, fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr (.inl k), ?_⟩))))))), fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩))⟩
    rw [e, h.mem]
/-- **from the head of the loop on**: a record of kind 5, 12, 8 or 10 does what `Obey` says, or the machine stops -/
theorem does_keys (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 5 ∨ nat4 r 12 = 12 ∨ nat4 r 12 = 8 ∨ nat4 r 12 = 10 ∨ nat4 r 12 = 18) : Flow (fun d' l' c' => (Asked r p c.mem d d' l' c') ∧ (Came r c'.mem)) d (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  have hm : ∀ {c1 : Cpu}, Got r p c.mem c1 → Home c1.mem := fun g => H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)
  have same : ∀ {c1 : Cpu} (z : Option (UInt64 × UInt64)), Got r p c.mem c1 → Got r p c.mem { c1 with cmp := z } := fun z g => ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩
  rcases k with k | k | k | k | k
  · refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.key) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 5 Code.key (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z g⟩)) ?_
    intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
    · exact .now ⟨.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩, fun l => by omega⟩
    · exact key_ok g (hm g) k
  · refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.poll) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 12 Code.poll (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z g⟩)) ?_
    intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
    · exact .now ⟨.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩, fun l => by omega⟩
    · exact poll_ok g.at' g.mem (hm g) (.inr k) (fun _ _ => rfl) g.base
  · refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.print) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 8 Code.print (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z g⟩)) ?_
    intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
    · exact .now ⟨.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩, fun l => by omega⟩
    · exact (print_ok g (hm g) k).mono fun _ _ _ u => ⟨u, fun _ => ⟨fun q => by omega, fun q => by omega⟩⟩
  · refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.forward) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 10 Code.forward (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z g⟩)) ?_
    intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
    · exact .now ⟨.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩, fun l => by omega⟩
    · exact (forward_ok g (hm g) k).mono fun _ _ _ u => ⟨u, fun _ => ⟨fun q => by omega, fun q => by omega⟩⟩
  · refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((l = behind Code.nap) ∧ (Got r p c.mem c1))) (reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => picks 18 Code.nap (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr ⟨rfl, same z g⟩)) ?_
    intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨rfl, g⟩
    · exact .now ⟨.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩, fun l => by omega⟩
    · exact nap_ok g (hm g) k
end Sand
