-- SPDX-License-Identifier: GPL-2.0-only
import Round
import Whole
/-! # The two models of the base are one: `Desk.obey`, on which `screen_is` stands, says what `Base.obey` says, and that is what the machine code does (`round`) -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
theorem look_same (m : Base.Mem) (a n : Nat) : Desk.look m a n = Base.slice m a n := by
  unfold Desk.look Base.slice; rw [List.range_eq_range', show List.range' a n = (List.range' 0 n).map (a + ·) by rw [List.map_add_range']; rfl, List.map_map]; rfl
theorem four_same (r : List UInt8) (i : Nat) : Desk.four r i = Base.nat4 r i := by unfold Desk.four Desk.two Desk.at' Base.nat4; rw [show i + 2 + 1 = i + 3 from rfl]; omega
theorem write_same : @Desk.write = @Base.write := rfl
theorem le8_same (n : Nat) (h : n < 2 ^ 64) : Desk.le8 n = Base.word (UInt64.ofNat n) := by
  rw [Base.word_bytes (UInt64.ofNat n) n (by simp; omega)]; unfold Desk.le8 Desk.le4; simp only [List.cons_append, List.nil_append, Nat.div_div_eq_div_mul]
theorem slice_same (r : List UInt8) (h : 16 ≤ r.length) : Desk.slice r 4 8 = (r.drop 4).take 8 := by
  apply List.ext_getElem
  · rw [Desk.slice_len, List.length_take, List.length_drop]; omega
  · intro i h1 h2; rw [Desk.slice_len] at h1; simp [Desk.slice, List.getElem_range', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 + i < r.length by omega)]
theorem write_swap (m : Base.Mem) (a b : Nat) (l l' : List UInt8) (h : a + l.length ≤ b ∨ b + l'.length ≤ a) : Base.write (Base.write m a l) b l' = Base.write (Base.write m b l') a l := by
  funext i; unfold Base.write; split <;> split <;> first | rfl | (exfalso; omega)
/-- **what the programs do**: each gives what our Lean function says, if the input is at most 1 MiB and the output at most 2 MiB. This is `on_x86` (desk/x86.sh) -/
def Means (P : Progs) : Prop := ∀ k < 3, ∀ x : List UInt8, x.length ≤ 1048576 → (Desk.program k x).length ≤ 2097152 → P.sem k x = some (Desk.program k x)
/-- the same memory, and each line of the screen that the one model knows is drawn so in the other -/
structure Twin (F : Firm) (M : Desk.Mach) (s : Base.State) : Prop where
  mem : M.mem = s.mem
  screen : ∀ Y X, Y < F.high → X < (M.screen Y).length → Base.lit s.drawn Y X = some ((M.screen Y).getD X 0)
/-- **one record**: where `Desk.obey` does not stop, `Base.obey` does the same -/
theorem obey_same (hS : Means P) {M s} (L : Twin F M s) (r : List UInt8) : match Desk.obey (4 * F.step) F.high M r with
    | .go M1 => ∃ s1, Base.obey (outside F P) s r = .go s1 ∧ Twin F M1 s1
    | .again M1 r1 => M1 = M ∧ Base.obey (outside F P) s r = .again s r1
    | .wait => Base.obey (outside F P) s r = .key s
    | .stop => True := by
  unfold Desk.obey; dsimp only; simp only [four_same, show Desk.SIZE = Base.size from rfl]
  by_cases c0 : r.length < 16
  · rw [if_pos c0]; trivial
  rw [if_neg c0]
  by_cases c1 : Base.nat4 r 12 = 1
  · rw [if_pos c1]; by_cases h : (Base.nat4 r 0 + Base.nat4 r 8 ≤ Base.size ∧ Base.nat4 r 4 + Base.nat4 r 8 ≤ Base.size) ∧ (Base.nat4 r 0 + Base.nat4 r 8 ≤ Base.nat4 r 4 ∨ Base.nat4 r 4 + Base.nat4 r 8 ≤ Base.nat4 r 0)
    · rw [if_pos (show _ from h)]; refine ⟨{ s with mem := Base.write s.mem (Base.nat4 r 4) (Base.slice s.mem (Base.nat4 r 0) (Base.nat4 r 8)) }, by unfold Base.obey; dsimp only; rw [if_neg c0, if_pos c1, if_pos h], ⟨?_, L.screen⟩⟩; dsimp only; rw [look_same, L.mem]; rfl
    · rw [if_neg (show ¬ _ from h)]; trivial
  rw [if_neg c1]; by_cases c2 : Base.nat4 r 12 = 2
  · rw [if_pos c2]; by_cases h : Base.nat4 r 0 + 8 ≤ Base.size
    · rw [if_pos (show _ from h)]; refine ⟨{ s with mem := Base.write s.mem (Base.nat4 r 0) ((r.drop 4).take 8) }, by unfold Base.obey; dsimp only; rw [if_neg c0, if_neg c1, if_pos c2, if_pos h], ⟨?_, L.screen⟩⟩; dsimp only; rw [slice_same r (by omega), L.mem]; rfl
    · rw [if_neg (show ¬ _ from h)]; trivial
  rw [if_neg c2]; by_cases c3 : Base.nat4 r 12 = 3
  · rw [if_pos c3]; by_cases h : Base.nat4 r 4 ≤ 1048576 ∧ Base.nat4 r 0 < 3
    rotate_left
    · rw [if_neg h]; trivial
    rw [if_pos h]; by_cases sh : 2097152 < (Desk.program (Base.nat4 r 0) (Desk.look M.mem 0 (Base.nat4 r 4))).length
    · rw [if_pos sh]; trivial
    rw [if_neg sh]
    have p := hS _ h.2 (Desk.look M.mem 0 (Base.nat4 r 4)) (by rw [Desk.look_len]; exact h.1) (Nat.not_lt.1 sh)
    rw [look_same, L.mem] at p sh ⊢
    by_cases a2 : Base.nat4 r 0 = 2
    · rw [if_pos a2]; by_cases ne : Desk.program (Base.nat4 r 0) (Base.slice s.mem 0 (Base.nat4 r 4)) = []
      · rw [if_pos ne]; trivial
      · rw [if_neg ne]
        refine ⟨rfl, ?_⟩; unfold Base.obey; dsimp only; rw [if_neg c0, if_neg c1, if_neg c2, if_pos c3, if_pos h, if_pos a2]
        show (match P.sem 2 _ with | some (x :: l) => _ | _ => _) = _
        rw [a2] at p ne ⊢; rw [p]; split
        · next e => rw [Option.some.inj e]
        · next e => cases q : Desk.program 2 (Base.slice s.mem 0 (Base.nat4 r 4)) with | nil => exact absurd q ne | cons x l => exact absurd (by rw [q]) (e x l)
    · rw [if_neg a2]; refine ⟨{ s with mem := Base.cell (Base.cell (Base.write s.mem Base.OUT (Desk.program (Base.nat4 r 0) (Base.slice s.mem 0 (Base.nat4 r 4)))) 0 0) 1 (Desk.program (Base.nat4 r 0) (Base.slice s.mem 0 (Base.nat4 r 4))).length }, ?_, ⟨?_, L.screen⟩⟩
      · unfold Base.obey; dsimp only; rw [if_neg c0, if_neg c1, if_neg c2, if_pos c3, if_pos h, if_neg a2]
        show (match P.sem (Base.nat4 r 0) _ with | none => _ | some l => _) = _; rw [p]
      · dsimp only; generalize Desk.program (Base.nat4 r 0) (Base.slice s.mem 0 (Base.nat4 r 4)) = o at *
        unfold Base.cell; rw [Base.eight_eq _ (by decide), Base.eight_eq _ (by omega), le8_same 0 (by decide), le8_same _ (by omega)]
        have := write_append (Base.write s.mem Base.OUT o) (Base.CELLS + 8 * 0) (Base.word (UInt64.ofNat 0)) (Base.word (UInt64.ofNat o.length))
        rw [Base.word_len] at this; exact this.symm
  rw [if_neg c3]; by_cases c5 : Base.nat4 r 12 = 5
  · rw [if_pos c5]; dsimp only; unfold Base.obey; dsimp only; rw [if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_neg (by omega), if_pos c5]
  rw [if_neg c5]; by_cases h : Base.nat4 r 12 % 256 = 6 ∧ (Base.nat4 r 0 + Base.nat4 r 8 * (Base.nat4 r 12 / 256) ≤ Base.size ∧ (Base.nat4 r 12 / 256 ≤ 4 * F.step ∧ Base.nat4 r 4 + Base.nat4 r 8 ≤ F.high))
  · rw [if_pos (show _ from h)]
    refine ⟨{ s with drawn := (Base.nat4 r 12 / 256, Base.nat4 r 4, Base.slice s.mem (Base.nat4 r 0) (Base.nat4 r 8 * (Base.nat4 r 12 / 256))) :: s.drawn }, by unfold Base.obey; dsimp only; rw [if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_neg (by omega), if_neg c5]; exact if_pos h, ⟨L.mem, fun Y X hY hX => ?_⟩⟩
    dsimp only at hX ⊢; generalize Base.nat4 r 12 / 256 = z at *; generalize Base.nat4 r 0 = a at *; generalize Base.nat4 r 4 = b at *; generalize Base.nat4 r 8 = n at *
    rw [Base.lit, Base.slice_len]; by_cases q : b ≤ Y ∧ Y < b + n
    · rw [if_pos q] at hX ⊢; rw [Desk.look_len] at hX
      have k : (Y - b + 1) * z ≤ n * z := Nat.mul_le_mul_right z (by omega); rw [Nat.add_mul, Nat.one_mul] at k
      rw [if_pos ⟨q.1, hX, by omega⟩, Base.slice_get _ _ _ _ (by omega), look_same, Base.slice_get _ _ _ _ hX, L.mem, Nat.add_assoc]
    · rw [if_neg q] at hX ⊢; rw [if_neg]
      · exact L.screen Y X hY hX
      · rintro ⟨k1, k2, k3⟩; have : n * z ≤ (Y - b) * z := Nat.mul_le_mul_right z (by omega); omega
  · rw [if_neg (show ¬ _ from h)]; trivial
/-- a wait as the specification has it: a key, its letter; or a tick with a time, 16 times 0 if the clock failed -/
def event : Happen → Desk.Event
  | .key x => .key (letter x).toNat
  | .tick t => .tick (t.getD (List.replicate 16 0))
/-- what this base makes of it: the same. (In the bases with a mistake, base/bad, something else stands here) -/
def made : Happen → Desk.Event := event
theorem hear_same {M s} (L : Twin F M s) (e : Happen) : Twin F (Desk.hear M (made e)) (heard s e) := by
  cases e with
  | key x =>
    refine ⟨?_, L.screen⟩; show Base.write M.mem (Base.CELLS + 24) (Desk.le8 (letter x).toNat ++ Desk.le8 0) = Base.write (Base.write s.mem (Base.CELLS + 24) (Base.word (letter x))) (Base.CELLS + 32) (Base.word 0)
    have := write_append s.mem (Base.CELLS + 24) (Base.word (letter x)) (Base.word 0)
    rw [L.mem, le8_same _ (UInt64.toNat_lt _), le8_same 0 (by decide), UInt64.ofNat_toNat]; exact this.symm
  | tick t =>
    refine ⟨?_, L.screen⟩; show Base.write M.mem (Base.CELLS + 32) (Desk.le8 1 ++ t.getD (List.replicate 16 0)) = Base.write (Base.write s.mem (Base.CELLS + 40) (t.getD (List.replicate 16 0))) (Base.CELLS + 32) (Base.word 1)
    have := write_append s.mem (Base.CELLS + 32) (Base.word 1) (t.getD (List.replicate 16 0))
    rw [write_swap _ _ _ _ _ (.inr (by rw [Base.word_len]; exact Nat.le_refl _)), L.mem, le8_same 1 (by decide)]; exact this.symm
theorem letter_small (x : Option UInt64) : (letter x).toNat < 65536 := by
  cases x with
  | none => decide
  | some x => unfold letter; dsimp only; rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega
theorem made_ok (e : Happen) (h : ∀ t, e = .tick (some t) → t.length = 16) : (made e).Ok := by
  cases e with
  | key x => exact letter_small x
  | tick t => cases t with | none => exact List.length_replicate | some t => exact h t rfl
end Asm
