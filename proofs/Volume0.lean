-- SPDX-License-Identifier: GPL-2.0-only
import Program
/-! # A FAT32 volume with one file in it, any file of at most 1 MiB
For the example in code/Whole86.lean: 2560 sectors, clusters of 128 sectors, one table; the directory is cluster 2, the file `S` begins at cluster 3 and lies in one piece. -/
set_option autoImplicit false
namespace Volume0
open Fat
/-- the low `n` bytes of a number -/
def low (n : Nat) (v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i).toUInt8
def boot : List UInt8 := (List.range 512).map fun i => if i = 12 then 2 else if i = 13 then 128 else if i = 14 then 1 else if i = 16 then 1 else if i = 33 then 10 else if i = 36 then 1 else if i = 44 then 2 else if i = 510 then 0x55 else if i = 511 then 0xAA else 0
/-- how many clusters `n` bytes need -/
def need (n : Nat) : Nat := (n + 65535) / 65536
/-- number `c` of the table -/
def link (n c : Nat) : Nat := if c + 1 < 3 + need n then c + 1 else 0x0FFFFFFF
def table (n : Nat) : List UInt8 := (List.range 512).map fun i => (link n (i / 4) / 256 ^ (i % 4)).toUInt8
def entry0 (n : Nat) : List UInt8 := Sandbox.entry [83] ++ [0x20] ++ List.replicate 14 0 ++ low 2 3 ++ low 4 n
def dir (n : Nat) : List UInt8 := entry0 n ++ List.replicate 480 0
def data (f : List UInt8) (s : Nat) : List UInt8 := (List.range 512).map fun i => f.getD (s * 512 + i) 0
/-- its sectors -/
def sector (f : List UInt8) (s : Nat) : List UInt8 := if s = 0 then boot else if s = 1 then table f.length else if s = 2 then dir f.length else if s < 130 then List.replicate 512 0 else data f (s - 130)
def V0 : Vol := ⟨128, 1, 2, 21, 2⟩
theorem vol0 (f : List UInt8) : vol (sector f 0) = some V0 := by
  have h : ∀ (o : Option Vol), o.map (fun V => [V.per, V.table, V.data, V.top, V.root]) = some [128, 1, 2, 21, 2] → o = some V0 := by
    rintro (_ | ⟨a, b, c, d, e⟩) h
    · cases h
    · injection h with h; simp only [List.cons.injEq, and_true] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
  exact h _ (by show (vol boot).map _ = _; decide +kernel)
theorem le_low (l : List UInt8) (i v : Nat) (h : ∀ j, j < 4 → l.getD (i + j) 0 = (v / 256 ^ j).toUInt8) (s : v < 4294967296) : le l i 4 = v := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [le, Nat.add_assoc, Nat.reduceAdd]; rw [Nat.add_zero] at h0; rw [h0, h1, h2, h3]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow, Nat.div_one]; omega
theorem getD_map {n i : Nat} (g : Nat → UInt8) (h : i < n) : ((List.range n).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
section
variable (f : List UInt8) (small : f.length ≤ 1048576) (some' : 0 < f.length)
theorem after0 (c : Nat) (hc : c < 128) : after (sector f) V0 c = link f.length c := by
  unfold after V0; dsimp only; rw [Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
  have l : link f.length c < 2 ^ 28 := by unfold link; split <;> omega
  rw [show sector f (1 + 0) = table f.length from rfl, le_low _ _ (link f.length c) (fun j hj => ?_) (by omega), Nat.mod_eq_of_lt l]
  unfold table; rw [getD_map _ (by omega), show (c * 4 + j) / 4 = c by omega, show (c * 4 + j) % 4 = j by omega]
include small some' in
theorem chain0 (j : Nat) : ∀ (i : Nat), i + j = need f.length → 0 < j → chain (sector f) V0 j (3 + i) = some (List.range' (3 + i) j) := by
  have nd : need f.length ≤ 16 := by unfold need; omega
  induction j with
  | zero => intro i _ h; omega
  | succ j ih =>
    intro i h _
    have o : ok V0 (3 + i) := by unfold ok V0; dsimp only; omega
    unfold chain; rw [if_pos o, after0 f (3 + i) (by omega)]
    by_cases z : j = 0
    · subst z; unfold link; rw [if_neg (by omega)]; rfl
    · unfold link; rw [if_pos (by omega), show 3 + i + 1 = 3 + (i + 1) by omega, ih (i + 1) (by omega) (by omega)]; rfl
theorem flatMap_same {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]
theorem flat (m : Nat) (g : Nat → UInt8) (a n : Nat) : ((List.range' a n).flatMap fun s => (List.range m).map fun i => g ((s - a) * m + i)) = (List.range (n * m)).map g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.flatMap_append, ih, show (n + 1) * m = n * m + m from Nat.succ_mul n m, List.range_add, List.map_append, List.map_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1; refine List.map_congr_left fun i _ => ?_; show g _ = g _; congr 1; rw [show a + 1 * n - a = n by omega]
theorem cluster_bytes (c : Nat) (h : 3 ≤ c) : bytes (sector f) V0 c = (List.range 65536).map fun i => f.getD ((c - 3) * 65536 + i) 0 := by
  unfold bytes first V0; dsimp only
  rw [← flat 512 (fun i => f.getD ((c - 3) * 65536 + i) 0) (2 + (c - 2) * 128) 128]
  refine flatMap_same fun s hs => ?_
  rw [List.mem_range'_1] at hs
  unfold sector; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; unfold data
  refine List.map_congr_left fun i _ => ?_
  congr 1; omega
include small some' in
theorem all_bytes : ((List.range' 3 (need f.length)).flatMap (bytes (sector f) V0)).take f.length = f := by
  rw [flatMap_same (g := fun c => (List.range 65536).map fun i => f.getD ((c - 3) * 65536 + i) 0) fun c hc => cluster_bytes f c (by rw [List.mem_range'_1] at hc; omega), flat 65536 (fun i => f.getD i 0)]
  have n : f.length ≤ need f.length * 65536 := by unfold need; omega
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
/-- the sectors have 512 bytes each -/
theorem full0 (s : Nat) : (sector f s).length = 512 := by
  unfold sector; repeat' split
  · decide +kernel
  · simp [table]
  · simp [dir, entry0, low, show (Sandbox.entry [83]).length = 11 from by decide +kernel]
  · simp
  · simp [data]
/-- the entry of the file, byte by byte -/
theorem entry_is (n : Nat) : entry0 n = [83, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 0x20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, (n / 1).toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8] := by
  unfold entry0; rw [show Sandbox.entry [83] = [83, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32] by decide +kernel]; rfl
theorem cluster0 (n : Nat) : cluster (entry0 n) = 3 := by
  unfold cluster; rw [entry_is]; simp only [le, List.getD_cons_succ, List.getD_cons_zero]; decide
theorem size0 (n : Nat) (h : n < 4294967296) : le (entry0 n) 28 4 = n := by
  refine le_low _ _ _ (fun j hj => ?_) h
  rw [entry_is]; rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp only [Nat.add_zero, Nat.reduceAdd, Nat.reducePow, List.getD_cons_succ, List.getD_cons_zero]
theorem found0 : find (sector f) V0 (Sandbox.entry [83]) 4096 2 = some (entry0 f.length) := by
  have o : ok V0 2 := by unfold ok V0; decide
  have r : List.range' (first V0 2) V0.per = 2 :: List.range' 3 127 := rfl
  have e : entries (sector f 2) = entry0 f.length :: (List.range' 1 15).map fun i => ((sector f 2).drop (32 * i)).take 32 := by
    unfold entries; rw [show List.range 16 = 0 :: List.range' 1 15 from rfl, List.map_cons]; congr 1
  unfold find; rw [if_pos o, r, List.flatMap_cons, e, List.cons_append]; unfold pick
  rw [if_neg (by rw [entry_is]; exact (by decide : ¬ (83 : UInt8) = 0)), if_pos ⟨by rw [entry_is]; exact (by decide : (83 : UInt8) ≠ 0xE5), by rw [entry_is]; exact (by decide : (0x20 : UInt8) &&& 8 = 0), by rw [entry_is, show Sandbox.entry [83] = [83, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32] by decide +kernel]; rfl⟩]
include small some' in
/-- **the file is there, whatever its bytes are** -/
theorem file0 : Fat.file (sector f) [Sandbox.entry [83]] = some f := by
  have z := size0 f.length (by omega)
  have c := cluster0 f.length
  have nd : ¬ isDir (entry0 f.length) := by unfold isDir; rw [entry_is]; exact (by decide : ¬ ((0x20 : UInt8) &&& 16 ≠ 0))
  unfold Fat.file; rw [vol0, Option.bind_some]; unfold walk; rw [show V0.root = 2 from rfl, found0, Option.bind_some, if_pos rfl, if_neg nd, Option.bind_some]; dsimp only
  rw [z, c, show (f.length + V0.per * 512 - 1) / (V0.per * 512) = need f.length by unfold need V0; dsimp only; congr 1, if_neg (by omega), if_pos (by unfold need; omega)]
  have := chain0 f small some' (need f.length) 0 (by omega) (by unfold need; omega); rw [Nat.add_zero] at this
  rw [this, Option.map_some, all_bytes f small some']
include small some' in
/-- `Sandbox.program` takes it -/
theorem program0 : Sandbox.program 2560 (sector f) [83] = some f := by
  unfold Sandbox.program; rw [file0 f small some']; dsimp only
  exact if_pos ⟨some', small, by unfold total; show le boot 32 4 ≤ 2560; decide +kernel⟩
end
end Volume0
