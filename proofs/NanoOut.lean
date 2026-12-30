-- SPDX-License-Identifier: GPL-2.0-only
import NanoState
/-! # nano = Lean, 14: what `out` writes is the state of the next round; and the first two rounds -/
namespace Files
open Fat (At le Vol ok first vol)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
/-- the numbers in a buffer, as 4 bytes keep them -/
def ofBuf (b : Buf) (i : Nat) : Nat := nb b i % 2 ^ 32
def marksOf (V : Vol) (b : Buf) : List UInt8 := (List.range' 64 V.top).map fun j => (b.getD j 0).toUInt8
def listOf (V : Vol) (b : Buf) (l : Nat) : List Nat := (List.range' (64 + V.top) l).map fun j => nb b j % 2 ^ 32
/-- the sectors that the next round gets -/
def readsOf (V : Vol) (b : Buf) (l : Nat) : List Nat := if nb b 0 = 5 then [nb b 19, nb b 34, nb b 41, nb b 54] else (listOf V b l).flatMap fun a => List.range' (first V (low31 a)) V.per
theorem num_mod (a : Nat) : num 4 (a % 2 ^ 32) = num 4 a := by
  apply same_bytes (num_len _ _) (num_len _ _); intro j h; rw [num_byte _ _ _ h, num_byte _ _ _ h]; apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']; have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with e | e | e | e <;> subst e <;> simp only [Nat.reducePow] <;> omega
/-- what `out` needs of a buffer -/
structure Outs (V : Vol) (b : Buf) (N : Nat → Nat) (l : Nat) : Prop where
  long : b.length = 64 + V.top + l
  few : l ≤ 1024
  phase : nb b 0 ≠ 2 ∧ nb b 0 < 2 ^ 32
  three : nb b 3 = N 3
  op : nb b 47 < 2 ^ 32 ∧ (nb b 47 = 3 ↔ N 47 = 3)
  list : nb b 15 = l
  top : nb b 9 = V.top
  tab : nb b 11 = N 11
  per : nb b 4 = V.per
  data : nb b 8 = V.data
  last : nb b 0 = 5 → l = 0
  fine : nb b 0 ≠ 5 → ∀ j < l, nb b (64 + V.top + j) < 2 ^ 32 ∧ 2 ≤ low31 (nb b (64 + V.top + j)) ∧ low31 (nb b (64 + V.top + j)) ≤ 65536 ∧ first V (low31 (nb b (64 + V.top + j))) + V.per < 2 ^ 32
  fine' : nb b 0 = 5 → nb b 19 < 2 ^ 32 ∧ nb b 34 < 2 ^ 32 ∧ nb b 41 < 2 ^ 32 ∧ nb b 54 < 2 ^ 32
attribute [local irreducible] Change.copy Change.cells Change.words Change.byts Change.tAB Change.bat Change.g
/-- **The next round begins with the numbers of this buffer**, the same names and table, and the sectors that were asked for -/
theorem out_next (tp : V.top ≤ 65536) (per : V.per ≤ 128) {N : Nat → Nat} {names : List UInt8} {list : List Nat} {marks tab rest : List UInt8} (S : St x N names list marks tab rest) (hx : x.length < 2 ^ 21) (nl : names.length ≤ 4096)
    {b : Buf} {l : UInt64} (O : Outs V b N l.toNat) (h : Change.m x = Change.out x l b) {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) :
    St (bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab ++ (readsOf V b l.toNat).flatMap D) (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab ((readsOf V b l.toNat).flatMap D) ∧
    Run k (bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab ++ (readsOf V b l.toNat).flatMap D) := by
  have hx' : x.length < 2 ^ 42 := by omega
  obtain ⟨_, pb, _, pt, _⟩ := S.places hx'; have len := S.length; have tl := S.tabled; have few := O.few
  have g9 : (bget b 9).toNat = V.top := O.top
  have g11 : (bget b 11).toNat = N 11 := O.tab
  have lm : ∀ i, ofBuf b i < 2 ^ 32 := fun i => Nat.mod_lt _ (by decide)
  have o : ∀ i a, nb b i = a → a < 2 ^ 32 → ofBuf b i = a := fun i a e h => by unfold ofBuf; rw [e, Nat.mod_eq_of_lt h]
  have o0 : ofBuf b 0 = nb b 0 := o 0 _ rfl O.phase.2
  have T : St (bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab ++ (readsOf V b l.toNat).flatMap D) (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab ((readsOf V b l.toNat).flatMap D) :=
    ⟨rfl, fun i _ => lm i, by rw [o 3 _ O.three (S.low 3 (by decide))]; simp only [(show ofBuf b 47 = 3 ↔ N 47 = 3 by unfold ofBuf; rw [Nat.mod_eq_of_lt O.op.1]; exact O.op.2)]; exact S.named, by unfold listOf; rw [List.length_map, List.length_range', o 15 _ O.list (by omega)],
      fun a m => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by decide), by rw [o0, if_neg O.phase.1, o 9 _ O.top (by omega)]; simp [marksOf], by rw [o 11 _ O.tab (S.low 11 (by decide))]; exact tl⟩
  have lenT := T.length; rw [List.length_append] at lenT
  have ll : (listOf V b l.toNat).length = l.toNat := by simp [listOf]
  have ml : (marksOf V b).length = V.top := by simp [marksOf]
  rw [ll, ml] at lenT
  have e64 : (64 + bget b 9).toNat = 64 + V.top := by rw [UInt64.toNat_add, g9]; simp only [UInt64.reduceToNat]; omega
  have e64l : (64 + bget b 9 + l).toNat = 64 + V.top + l.toNat := by rw [UInt64.toNat_add, e64]; omega
  have sum : (Change.bat x + 4 * l + bget b 9 + 512 * bget b 11).toNat = (bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab).length := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, pb, g9, g11]; simp only [UInt64.reduceToNat]; omega
  have te : (Change.tAB x + 512 * bget b 11).toNat = (Change.tAB x).toNat + tab.length := by rw [UInt64.toNat_add, UInt64.toNat_mul, g11, tl]; simp only [UInt64.reduceToNat]; omega
  have A1 := S.at_names; have A2 := S.at_table; rw [← pt] at A2
  have mids : ∀ q : Bytes, Change.copy (len' x) x (Change.tAB x) (Change.tAB x + 512 * bget b 11) (Change.byts 65536 64 (64 + bget b 9) b (Change.words 1024 (64 + bget b 9) (64 + bget b 9 + l) b (Change.copy 4096 x 256 (Change.bat x) (Change.cells 64 0 b q)))) = q ++ bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab := by
    intro q
    have cl : (List.range 64).flatMap (fun j => num 4 (bget b (0 + .ofNat j)).toNat) = (List.range 64).flatMap fun j => num 4 (nb b j) := flatMap_same _ _ _ fun j hj => by
      rw [List.mem_range] at hj; congr 1; show nb b _ = _; congr 1; rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
    rw [cells_eq, cl, copy_eq hx' 4096 256 _ names _ A1 pb nl, words_eq _ _ _ _ _ (by rw [e64, e64l]; omega) (by rw [e64l]; omega), byts_eq _ _ _ _ _ (by rw [e64]; simp only [UInt64.reduceToNat]; omega) (by rw [e64]; omega), copy_eq hx' _ _ _ tab _ A2 te (by unfold len'; omega), e64, e64l]
    unfold bytesOf listOf marksOf; simp only [UInt64.reduceToNat, List.append_assoc, List.flatMap_map, Nat.add_sub_cancel_left, num_mod, ofBuf]
  have key : Wants' D data (num 4 (bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab).length ++ bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab) (Change.out x l b) (readsOf V b l.toNat) := by
    unfold Change.out; dsimp only; rw [w4_num, sum, List.nil_append, mids]
    generalize num 4 (bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab).length ++ bytesOf (ofBuf b) names (listOf V b l.toNat) (marksOf V b) tab = q
    unfold readsOf; by_cases f : nb b 0 = 5
    · obtain ⟨f1, f2, f3, f4⟩ := O.fine' f
      rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact f), if_pos f]; exact ((Wants'.one f1).trans (.one f2)).trans ((Wants'.one f3).trans (.one f4))
    · rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact f), if_neg f]
      have := rcs_says (D := D) (data := data) (b := b) O.per O.data per 1024 (64 + bget b 9) (64 + bget b 9 + l) q (by rw [e64, e64l]; omega) (by rw [e64l]; omega) fun j a c => by
        rw [e64] at a; rw [e64l] at c; have := (O.fine f (j - (64 + V.top)) (by omega)).2; rwa [show 64 + V.top + (j - (64 + V.top)) = j by omega] at this
      rw [e64, e64l, Nat.add_sub_cancel_left] at this; unfold listOf; rw [List.flatMap_map]
      rw [flatMap_same (fun a => List.range' (first V (low31 (nb b a % 2 ^ 32))) V.per) (fun a => List.range' (first V (low31 (nb b a))) V.per) _ fun a _ => by unfold low31; rw [show nb b a % 2 ^ 32 % 2 ^ 31 = nb b a % 2 ^ 31 by omega]]
      exact this
  have G := Runs.more (Run := Run) (by omega) h key h'
  exact ⟨T, G⟩
end Files
