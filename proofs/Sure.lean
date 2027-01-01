-- SPDX-License-Identifier: GPL-2.0-only
import Again
/-! # From Enter to the first step of the program, each round gives only records that the base takes
proofs/Begun.lean says so if the numbers in the cells are possible. Here: they are. Together with level/Serves.lean (`quiet_round`) the machine gets through each of these rounds, or it stops for a reason that has a name. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
open Takes (Sized)
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D0 : Nat → Nat → List UInt8} {d : Nat} {s t u : State} {r : Mem} {D : Nat → List UInt8} {a : List UInt8} {read : List Nat}
theorem asked_sure (G : Good E Z L D0 d s) (H : Asked' r (Fat.ask D [a] read) s) : Sized True s.next 0 (m s.next) := by
  refine Takes.fat_sized ((cell G 4 (by decide)).trans H.phase) ?_
  have c1 : (g s.next 1).toNat = (Fat.m (Fat.ask D [a] read)).length := (cell G 1 (by decide)).trans H.much
  have := Fat.m_len (Fat.ask D [a] read); omega
theorem wanted_sure {w : Nat} (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512) (ha : a.length = 11) (few : 12 + 516 * read.length ≤ 1000000) (H : Wanted r D (Fat.ask D [a] read) w s) : Sized True s.next 0 (m s.next) := by
  refine Takes.more_sized ((cell G 4 (by decide)).trans H.phase) ?_
  have c20 : (g s.next 20).toNat = (Fat.ask D [a] read).length := (cell G 20 (by decide)).trans H.ques.long
  rw [c20, ask_len hD ha read]; exact few
/-- in the last of these rounds a process runs: the program begins -/
theorem known_sure {A N : Nat} {w : List UInt8} {ws : List (List UInt8)} {f : List UInt8} (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512) (ha : a.length = 11) (hr : ∀ q ∈ read, q < 4294967296) (few : read.length ≤ 1939) (R : Ready' A N w ws r) (H : Known r (Fat.ask D [a] read) s)
    (hf : Fat.file D [a] = some f) (h1 : f.length ≤ 1048576) : Sized True s.next 1 (m s.next) := by
  have rest : ∀ (i : Nat), 0x1200088 ≤ i → i + 8 ≤ 0x12000A0 → n8 s.mem i = n8 r i := fun i _ _ => n8_congr fun j hj => H.rest _ (by unfold Stay; omega)
  have room := R.room
  refine Takes.program_sized ((cell G 4 (by decide)).trans H.phase) ?_ ?_ ?_
  · obtain ⟨_, _, _, _, b, _⟩ := known_list hD ha hr few H hf; omega
  · rw [cell G 18 (by decide), show CEL + 8 * (18 : UInt64).toNat = CEL + 144 from rfl, rest _ (by unfold CEL; omega) (by unfold CEL; omega)]; omega
  · rw [cell G 19 (by decide), show CEL + 8 * (19 : UInt64).toNat = CEL + 152 from rfl, rest _ (by unfold CEL; omega) (by unfold CEL; omega), R.much]; omega
/-- process 0 has got the typed rights: nothing that the search needs has changed -/
theorem ready_given {A N : Nat} {w : List UInt8} {ws : List (List UInt8)} {m : Mem} (R : Ready' A N w ws m) : Ready' A N w ws (given m) := by
  have off : ∀ (a : Nat), a + 8 ≤ 0x1330400 → n8 (given m) a = n8 m a := fun a ha => n8_congr fun j hj => given_off _ _ (by omega)
  have e18 := off (CEL + 144) (by unfold CEL; omega)
  exact ⟨(off (CEL + 136) (by unfold CEL; omega)).trans R.start, (off (CEL + 176) (by unfold CEL; omega)).trans R.count, fun i hi => (given_off _ _ (by unfold ASK; omega)).trans (R.ask i hi), (off (CEL + 152) (by unfold CEL; omega)).trans R.much, by rw [e18]; exact R.room, fun i hi => by
    have := R.room; rw [e18, given_off _ _ (by unfold WRD; omega)]; exact R.input i hi⟩
/-- **while `sys` looks for the file** -/
theorem sought_sure {n : Nat} (G : Good E Z L D0 d t) (hD : ∀ (q : Nat), (D q).length = 512) (ha : a.length = 11) (H : Sought r D a n t) (p : phase t = 5 ∨ phase t = 7) : Sized True t.next 0 (m t.next) := by
  cases H with
  | rights q => omega
  | none _ _ q => omega
  | asked read _ _ _ _ _ H => exact asked_sure G H
  | wanted read w _ _ few _ _ _ H => exact wanted_sure G hD ha few H
  | known _ _ _ _ _ _ _ _ H => have := H.phase; omega
end
/-- **the first three rounds**: Enter, the words, the second look -/
theorem typed_sure {b s t u : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) :
    (Sized True s.next 0 (m s.next)) ∧ (Round s t → Sized True t.next 0 (m t.next)) ∧ (Round s t → Round t u → Sized True u.next 0 (m u.next)) := by
  obtain ⟨d, L, G, o, low, few⟩ := low_blocks B r (by rw [f]; unfold starting; decide)
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
  have c12 : (g s.next 12).toNat = n8 s.mem (CEL + 96) := cell G 12 (by decide)
  refine ⟨?_, fun r1 => ?_, fun r1 r2 => Takes.again_sized (again_goes B r f key n0 n2 z r1 r2)⟩
  · exact Takes.enter_sized ((cell G 4 (by decide)).trans f) (UInt64.toNat_inj.1 ((cell G 2 (by decide)).trans key)) (fun e => by rw [e] at c12; have : (0 : UInt64).toNat = 0 := rfl; omega) (by omega)
  · have Gt := run_stage hE G t r1
    obtain ⟨pt, sp⟩ := enter_round G f key n0 n2 t r1
    have ll : (lineOf s).length = n8 s.mem (CEL + 96) := by simp [lineOf, slice]
    have wl := (words_plain (lineOf s) [] z (by simp) (by simp; omega)).2
    simp only [List.length_nil, Nat.zero_add] at wl
    have e1 : n8 t.mem (CEL + 8) = (joined (Sandbox.words (lineOf s) [])).length + 1 := by rw [sp.1, words_ok (lineOf s) (by omega)]; simp
    have c1 : (g t.next 1).toNat = n8 t.mem (CEL + 8) := cell Gt 1 (by decide)
    exact Takes.typed_sized ((cell Gt 4 (by decide)).trans pt) (fun e => by rw [e] at c1; have : (0 : UInt64).toNat = 0 := rfl; omega) (by omega)
end Sys
