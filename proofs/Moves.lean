-- SPDX-License-Identifier: GPL-2.0-only
import Reads
/-! # The records that copy, and write 8 bytes -/
namespace Asm
open Code Base
theorem write_append (m : Mem) (a : Nat) (l l' : List UInt8) : write (write m a l) (a + l.length) l' = write m a (l ++ l') := by
  funext i; simp only [write, List.length_append, List.getD_eq_getElem?_getD]
  by_cases h1 : a + l.length ≤ i ∧ i < a + l.length + l'.length
  · rw [if_pos h1, if_pos (by omega), List.getElem?_append_right (by omega)]; congr 2; omega
  · rw [if_neg h1]; by_cases h2 : a ≤ i ∧ i < a + l.length
    · rw [if_pos h2, if_pos (by omega), List.getElem?_append_left (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
theorem write_nil (m : Mem) (a : Nat) : write m a [] = m := by funext i; simp only [write, List.length_nil]; rw [if_neg (by omega)]
theorem word_ld (m : Mem) (a : Nat) : word (ld8 m a) = slice m a 8 := by
  have h : ∀ l : List UInt8, l.length = 8 → word (UInt64.ofNat (nat8 l)) = l := by
    intro l h; match l, h with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      have c0 := b0.toNat_lt; have c1 := b1.toNat_lt; have c2 := b2.toNat_lt; have c3 := b3.toNat_lt; have c4 := b4.toNat_lt; have c5 := b5.toNat_lt; have c6 := b6.toNat_lt; have c7 := b7.toNat_lt
      have e : (UInt64.ofNat (nat8 [b0, b1, b2, b3, b4, b5, b6, b7])).toNat = nat8 [b0, b1, b2, b3, b4, b5, b6, b7] := by simp [nat8, nat4]; omega
      rw [word_bytes _ _ e]; simp only [nat8, nat4, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd]
      simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega
  exact h _ (slice_len ..)
theorem slice_one (m : Mem) (a : Nat) : slice m a 1 = [m a] := by simp [slice]
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
def moveCode : List Ins := [.cmpi 14 8, .jcc below 212, .ld 0 12 0, .st 13 0 0, .lea 12 12 8, .lea 13 13 8, .num 0 8, .sub 14 0, .jmp move]
def restCode : List Ins := [.cmpi 14 0, .jcc equal 213, .ldb 0 12 0, .stb 13 0 0, .lea 12 12 1, .lea 13 13 1, .num 0 1, .sub 14 0, .jmp 212]
theorem at_move : behind move = moveCode ++ (behind move).drop moveCode.length := by decide +kernel
theorem at_212 : behind 212 = restCode ++ (behind 212).drop restCode.length := by decide +kernel
theorem at_213 : behind 213 = [.jr 10] ++ (behind 213).drop 1 := by decide +kernel
/-- registers 0, 12, 13 and 14 may differ -/
def Like (c c' : Cpu) : Prop := ∀ i, i ≠ 0 → i ≠ 12 → i ≠ 13 → i ≠ 14 → c'.reg i = c.reg i
theorem rest_ok {n x y L c s t} (h10 : c.reg 10 = place L) (hL : isPlace L) (hx : (c.reg 12).toNat = x) (hy : (c.reg 13).toNat = y) (hn : (c.reg 14).toNat = n) (r : canRead x n) (w : canWrite y n) (d : x + n ≤ y ∨ y + n ≤ x)
    (k : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → Leads F P Good Q ⟨behind L, c', s, t⟩) : Leads F P Good Q ⟨behind 212, c, s, t⟩ := by
  induction n generalizing x y c with
  | zero =>
    have e : c.reg 14 = 0 := UInt64.toNat_inj.1 hn
    rw [at_212]; apply does; unfold restCode; walk [e]
    refine ⟨by decide +kernel, ?_⟩; rw [at_213]; apply does; walk []
    exact .back h10 hL (k _ (fun _ _ _ _ _ => rfl) (by show c.mem = _; simp [slice, write_nil]))
  | succ n ih =>
    have e : c.reg 14 ≠ 0 := fun e => by rw [e] at hn; simp at hn
    rw [at_212]; apply does; unfold restCode; unfold canRead canWrite at *; nums at r w; walk [e, hx, hy]
    refine ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, ?_⟩, by omega⟩, by omega⟩
    refine ih (x := x + 1) (y := y + 1) (by exact h10) (add_nat hx 1 (by simp; omega)) (add_nat hy 1 (by simp; omega)) ?_ (by nums; omega) (by nums; omega) (by omega) ?_
    · show (c.reg 14 - 1).toNat = n; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; simp)]; simp [hn]
    · intro c' l m; refine k c' (fun i a b c' d => by rw [l i a b c' d]; simp [a, b, c', d]) ?_
      rw [m]; simp only
      rw [slice_other _ _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega), Nat.add_comm n 1, slice_append, slice_one, ← write_append]; rfl
theorem move_ok {L c s t} (n x y : Nat) (h10 : c.reg 10 = place L) (hL : isPlace L) (hx : (c.reg 12).toNat = x) (hy : (c.reg 13).toNat = y) (hn : (c.reg 14).toNat = n) (r : canRead x n) (w : canWrite y n) (d : x + n ≤ y ∨ y + n ≤ x)
    (k : ∀ c', Like c c' → c'.mem = write c.mem y (slice c.mem x n) → Leads F P Good Q ⟨behind L, c', s, t⟩) : Leads F P Good Q ⟨behind move, c, s, t⟩ := by
  induction n using Nat.strongRecOn generalizing x y c with
  | ind n ih =>
    have lt : (c.reg 14 < 8) = (n < 8) := by rw [UInt64.lt_iff_toNat_lt, hn]; rfl
    rw [at_move]; apply does; unfold moveCode; have r' := r; have w' := w; unfold canRead at r'; unfold canWrite at w'; nums at r' w'; walk [lt, hx, hy]
    refine ⟨fun h => ⟨by decide +kernel, rest_ok (by exact h10) hL hx hy hn r w d (fun c' l m => k c' l m)⟩, fun h => ⟨fun _ => ⟨fun _ _ => ⟨by decide +kernel, ?_⟩, by omega⟩, by omega⟩⟩
    refine ih (n - 8) (by omega) (x := x + 8) (y := y + 8) (by exact h10) (add_nat hx 8 (by simp; omega)) (add_nat hy 8 (by simp; omega)) ?_ (by unfold canRead; nums; omega) (by unfold canWrite; nums; omega) (by omega) ?_
    · show (c.reg 14 - 8).toNat = n - 8; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; simp; omega)]; simp [hn]
    · intro c' l m; refine k c' (fun i a b c' d => by rw [l i a b c' d]; simp [a, b, c', d]) ?_
      rw [m]; simp only
      rw [slice_other _ _ _ _ _ (by rw [word_len]; omega), word_ld, show n = 8 + (n - 8) by omega, slice_append, ← write_append, slice_len, show 8 + (n - 8) - 8 = n - 8 by omega]
/-! ## Writing into W -/
theorem At.move {F P s r p c c'} (h : At F P s r p c) (b : Nat) (l : List UInt8) (hb : b + l.length ≤ Base.size) (m : c'.mem = write c.mem (Code.W + b) l) : At F P { s with mem := write s.mem b l } r p c' := by
  obtain ⟨H, M, p1, p2, lo, hi, R⟩ := h; simp only [Base.size] at hb
  have g : ∀ i, 2197815296 ≤ i ∨ i < 2164260864 → c'.mem i = c.mem i := fun i h => by rw [m]; exact write_off _ _ _ _ (by nums; omega)
  refine ⟨H.move fun i hi => g i (by unfold Steady at hi; nums at hi; omega), fun i hi => ?_, ?_, ?_, lo, hi, ?_⟩
  · rw [m]; simp only [write]; by_cases q : b ≤ i ∧ i < b + l.length
    · rw [if_pos (by omega), if_pos q, show Code.W + i - (Code.W + b) = i - b by omega]
    · rw [if_neg (by omega), if_neg q]; exact M i hi
  · rw [← p1]; exact ld_congr fun i i1 _ => g i (by nums at i1; omega)
  · rw [← p2]; exact ld_congr fun i i1 _ => g i (by nums at i1; omega)
  · rw [slice_congr fun i i1 _ => g i (by nums at lo; omega)]; exact R
def copyCode : List Ins := List.flatten [Code.inside 8 2, Code.inside 1 2, [.mov 0 8, .add 0 2, .cmp 0 1, .jcc below 202, .jcc equal 202, .mov 0 1, .add 0 2, .cmp 8 0, .jcc below stop]]
def goCode : List Ins := [.num 0 Code.W, .mov 12 8, .add 12 0, .mov 13 1, .add 13 0, .mov 14 2, .adr 10 loop, .jmp move]
theorem at_copy : behind copy = copyCode ++ ([.lab 202] ++ behind 202) := by decide +kernel
theorem at_202 : behind 202 = goCode ++ (behind 202).drop goCode.length := by decide +kernel
theorem slice_W {F P s r p c} (h : At F P s r p c) (a n : Nat) (q : a + n ≤ Base.size) : slice c.mem (Code.W + a) n = slice s.mem a n := by
  apply List.ext_getElem (by simp [slice]); intro i h1 _; simp only [slice, List.length_map, List.length_range] at h1; simp only [slice, List.getElem_map, List.getElem_range, Nat.add_assoc]; exact h.mem _ (by omega)
theorem copy_ok {s r p c sc t} (G : Got F P s r p c) (hs : ¬((nat4 (r.take 16) 0 + nat4 (r.take 16) 8 ≤ Base.size ∧ nat4 (r.take 16) 4 + nat4 (r.take 16) 8 ≤ Base.size) ∧ (nat4 (r.take 16) 0 + nat4 (r.take 16) 8 ≤ nat4 (r.take 16) 4 ∨ nat4 (r.take 16) 4 + nat4 (r.take 16) 8 ≤ nat4 (r.take 16) 0)) → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (k : ∀ c', (nat4 (r.take 16) 0 + nat4 (r.take 16) 8 ≤ Base.size ∧ nat4 (r.take 16) 4 + nat4 (r.take 16) 8 ≤ Base.size) ∧ (nat4 (r.take 16) 0 + nat4 (r.take 16) 8 ≤ nat4 (r.take 16) 4 ∨ nat4 (r.take 16) 4 + nat4 (r.take 16) 8 ≤ nat4 (r.take 16) 0) → At F P { s with mem := write s.mem (nat4 (r.take 16) 4) (slice s.mem (nat4 (r.take 16) 0) (nat4 (r.take 16) 8)) } (r.drop 16) (p + 16) c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩) :
    Leads F P Good Q ⟨behind copy, c, sc, t⟩ := by
  obtain ⟨T, -, a, b, n, -, -, -⟩ := G; have V' := T.home.voice
  have la := nat4_lt (r.take 16) 0; have lb := nat4_lt (r.take 16) 4; have ln := nat4_lt (r.take 16) 8
  generalize nat4 (r.take 16) 0 = A at *; generalize nat4 (r.take 16) 4 = B at *; generalize nat4 (r.take 16) 8 = N at *
  have an : (c.reg 8 + c.reg 2).toNat = A + N := by rw [UInt64.toNat_add]; omega
  have bn : (c.reg 1 + c.reg 2).toNat = B + N := by rw [UInt64.toNat_add]; omega
  have go : ∀ c' : Cpu, A + N ≤ Base.size → B + N ≤ Base.size → A + N ≤ B ∨ B + N ≤ A → c'.mem = c.mem → c'.reg 8 = c.reg 8 → c'.reg 1 = c.reg 1 → c'.reg 2 = c.reg 2 → Leads F P Good Q ⟨behind 202, c', sc, t⟩ := by
    intro c' i1 i2 d m r8 r1 r2; simp only [Base.size] at i1 i2
    rw [at_202]; apply does; unfold goCode; walk [r8, r1, r2]
    refine ⟨by decide +kernel, move_ok (L := loop) N (Code.W + A) (Code.W + B) rfl (by decide +kernel) ?_ ?_ n (.inr (by nums; omega)) (by unfold canWrite; nums; omega) (by omega) fun c'' _ m' => k c'' ⟨⟨by simp only [Base.size]; omega, by simp only [Base.size]; omega⟩, d⟩ ?_⟩
    · show (c.reg 8 + 2164260864).toNat = _; rw [add_nat a _ (by simp; omega)]; nums; simp; omega
    · show (c.reg 1 + 2164260864).toNat = _; rw [add_nat b _ (by simp; omega)]; nums; simp; omega
    · refine T.move B _ (by rw [slice_len]; exact i2) ?_
      rw [m']; show write c'.mem _ (slice c'.mem _ _) = _; rw [m, slice_W T _ _ i1]
  rw [at_copy]; apply does; unfold copyCode; walk []
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, an, bn, a, b, UInt64.reduceToNat, does_if, does_goes]
  refine ⟨fun q => ⟨by decide +kernel, hs (by simp only [Base.size]; omega) _ V'⟩, fun h1 => ⟨fun q => ⟨by decide +kernel, hs (by simp only [Base.size]; omega) _ V'⟩, fun h2 => ⟨fun h3 => ⟨by decide +kernel, go _ (by simp only [Base.size]; omega) (by simp only [Base.size]; omega) (by omega) rfl rfl rfl rfl⟩, fun h3 => ⟨fun h4 => ⟨by decide +kernel, ?_⟩, fun h4 => ⟨fun q => ⟨by decide +kernel, hs (by have : A + N ≠ B := fun z => h4 (UInt64.toNat_inj.1 (by rw [an, b]; exact z)); omega) _ V'⟩, fun h5 => ?_⟩⟩⟩⟩⟩
  · exact go _ (by simp only [Base.size]; omega) (by simp only [Base.size]; omega) (.inl (by rw [← an, h4, b]; exact Nat.le_refl _)) rfl rfl rfl rfl
  · rw [does_through]; refine .through (c' := _) (l := [.lab 202]) rfl ?_
    exact go _ (by simp only [Base.size]; omega) (by simp only [Base.size]; omega) (by omega) rfl rfl rfl rfl
def pokeCode : List Ins := [.cmpi 8 (Code.SIZE - 8 + 1), .jcc atLeast stop, .ld 0 3 (4294967296 - 12), .num 1 Code.W, .add 1 8, .st 1 0 0, .jmp loop]
theorem at_poke : behind poke = pokeCode ++ (behind poke).drop pokeCode.length := by decide +kernel
theorem poke_ok {s r p c sc t} (G : Got F P s r p c) (hs : ¬nat4 (r.take 16) 0 + 8 ≤ Base.size → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (k : ∀ c', nat4 (r.take 16) 0 + 8 ≤ Base.size → At F P { s with mem := write s.mem (nat4 (r.take 16) 0) (((r.take 16).drop 4).take 8) } (r.drop 16) (p + 16) c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩) :
    Leads F P Good Q ⟨behind poke, c, sc, t⟩ := by
  obtain ⟨T, R, a, -, -, -, e, -⟩ := G; have V' := T.home.voice
  have la := nat4_lt (r.take 16) 0; have lo := T.lo; have hi := T.hi
  generalize nat4 (r.take 16) 0 = A at *
  rw [at_poke]; apply does; unfold pokeCode; nums at lo hi
  have e4 : (c.reg 3 + 18446744073709551604).toNat = p + 4 := by rw [e, UInt64.toNat_add]; simp; omega
  have em : (2164260864 + A) % 18446744073709551616 = 2164260864 + A := by omega
  walk [e4, a, em]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, a, UInt64.reduceToNat]
  refine ⟨fun q => ⟨by decide +kernel, hs (by simp only [Base.size]; omega) _ V'⟩, fun h => ⟨fun _ => ⟨fun _ => ⟨by decide +kernel, k _ (by simp only [Base.size]; omega) (T.move A _ ?_ ?_)⟩, by omega⟩, by omega⟩⟩
  · simp only [List.length_take, Base.size]; omega
  · rw [← R, slice_drop _ _ _ _ (by omega), slice_take _ _ _ _ (by omega), ← word_ld]; rfl
end Asm
