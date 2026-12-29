-- SPDX-License-Identifier: GPL-2.0-only
import ProgramTree
import Path
/-! # nano/tree.lean and the loop around it do what spec/Find.lean says -/
namespace Tree
open Find (rest below sayNot sayStop)
theorem upto_same : upto = Path.upto := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => funext x c i e; rw [upto, Path.upto, ih]
theorem copy_same : copy = _root_.copy := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => funext x i e o; rw [copy, _root_.copy, ih]
theorem lit_eq (n : Nat) : ∀ (x : List UInt8) (s : UInt64) (o : List UInt8), lit n x s o = o ++ Step.letters n s := by
  induction n with
  | zero => intro x s o; simp [lit, Step.letters]
  | succ n ih => intro x s o; rw [lit, Step.letters]; simp only [beq_iff_eq]; split
                 · simp
                 · rw [ih]; simp [put]
theorem copied {x i e l} (h : Seg x i e l) (o : List UInt8) : copy (len' x) x i e o = o ++ l := by rw [copy_same]; exact copy_all h o
theorem put10 (o : List UInt8) (k : UInt8) : put o k.toUInt64 = o ++ [k] := by simp [put]
/-- a line of `ls`: visible, with a space -/
def Good (l : Text) : Prop := (∀ c ∈ l, 32 ≤ c ∧ c < 127) ∧ 32 ∈ l
theorem Good.no {l} (h : Good l) : 10 ∉ l ∧ 0 ∉ l := ⟨fun q => absurd (h.1 _ q).1 (by decide), fun q => absurd (h.1 _ q).1 (by decide)⟩
def enc (ls : List Text) : Text := ls.flatMap (· ++ [10])
theorem ne8 (c : UInt8) : (fun b : UInt8 => decide (b ≠ c)) = (· != c) := by funext b; by_cases h : b = c <;> simp [bne, h]
/-- a line at i .. j - 1, a newline at j; the path at 6 .. e - 1 -/
structure At (x : List UInt8) (e i j : UInt64) (p l : Text) : Prop where
  path : Seg x 6 e p
  line : Seg x i j l
  nl : rd x j = 10
  good : Good l
section
variable {x : List UInt8} {e i j : UInt64} {p l : Text} (h : At x e i j p l)
include h
theorem nam_eq : Seg x i (nam x i j) (l.takeWhile (· ≠ 32) ++ [32]) ∧ Seg x (nam x i j) j (rest l) := by
  obtain ⟨h1, h2⟩ := Path.upto_eq 32 l _ x i j h.line h.line.fuel; rw [show (32 : UInt8).toUInt64 = 32 from rfl] at h1 h2
  rw [Path.drop_cut, if_pos h.good.2] at h2; obtain ⟨g1, g2, g3, g4⟩ := h2.cons
  unfold nam rest; rw [upto_same, ne8]; refine ⟨h1.join ?_, g3⟩
  have := h2.2.1; have b := h2.le; have c := g3.le
  exact ⟨h.line.1, by rw [this, List.cons_append, List.singleton_append]; congr 1; have := g3.2.1; simpa using this.symm, by rw [g4]; rfl, by omega⟩
theorem split_len : l.length = (l.takeWhile (· ≠ 32)).length + 1 + (rest l).length := by
  have a := (nam_eq h).1.le; have b := (nam_eq h).2.le; have c := h.line.le; simp only [List.length_append, List.length_singleton] at a; omega
theorem head_d : (rd x i == 100) = decide (l.head? = some 100) := by
  cases q : l with
  | nil => have := h.good.2; rw [q] at this; cases this
  | cons b t => have s := h.line; rw [q] at s; rw [s.cons.2.1, show (100 : UInt64) = (100 : UInt8).toUInt64 from rfl, Path.same8]; simp
theorem head_p : (rd x (nam x i j) == 112) = decide ((rest l).head? = some 112) := by
  have s := (nam_eq h).2
  cases q : rest l with
  | nil => rw [q] at s; rw [s.nil_eq, h.nl]; rfl
  | cons b t => rw [q] at s; rw [s.cons.2.1, show (112 : UInt64) = (112 : UInt8).toUInt64 from rfl, Path.same8]; simp
theorem dir_eq : (below p l = none ∧ dir x e i j = 0) ∨ ∃ name, below p l = some (p ++ name ++ [47]) ∧ dir x e i j ≠ 0 ∧ Seg x (nam x i j) (dir x e i j) name := by
  obtain ⟨s1, s2⟩ := nam_eq h; obtain ⟨k1, k2⟩ := Path.upto_eq 47 _ _ x _ j s2 s2.fuel
  obtain ⟨z1, z2⟩ := Path.upto_eq 92 _ _ x _ _ k1 k1.fuel
  have np : 0 < (nam x i j).toNat := by have := s1.le; simp only [List.length_append, List.length_singleton] at this; omega
  unfold dir; dsimp only; rw [upto_same, head_d h]
  rw [show (47 : UInt8).toUInt64 = 47 from rfl] at *; rw [show (92 : UInt8).toUInt64 = 92 from rfl] at *
  have e1 : (e - 6 + (Path.upto (len' x) x 47 (nam x i j) j - nam x i j)).toNat = p.length + ((rest l).takeWhile (· != 47)).length := by
    have a := h.path.size; have b := k1.size; have := h.path.le; have := k1.le; rw [UInt64.toNat_add, a, b]; omega
  have e2 : (Path.upto (len' x) x 92 (nam x i j) (Path.upto (len' x) x 47 (nam x i j) j) == Path.upto (len' x) x 47 (nam x i j) j) = decide (92 ∉ (rest l).takeWhile (· != 47)) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, z2.empty_iff, Path.drop_cut]; by_cases q : 92 ∈ (rest l).takeWhile (· != 47) <;> simp [q]
  have e3 : decide (e - 6 + (Path.upto (len' x) x 47 (nam x i j) j - nam x i j) < 190) = decide (p.length + ((rest l).takeWhile (· != 47)).length < 190) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, e1]; rfl
  rw [e2, e3]; unfold below; dsimp only; rw [ne8]
  by_cases q : l.head? = some 100 ∧ 92 ∉ (rest l).takeWhile (· != 47) ∧ p.length + ((rest l).takeWhile (· != 47)).length < 190
  · refine .inr ⟨_, by rw [if_pos q], ?_⟩
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨q.1, q.2.2⟩, q.2.1⟩)]
    exact ⟨fun z => by have := k1.le; rw [z] at this; simp only [UInt64.reduceToNat] at this; omega, k1⟩
  · refine .inl ⟨by rw [if_neg q], if_neg ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun z => q ⟨z.1.1, z.2, z.1.2⟩
theorem dir_none : (dir x e i j == 0) = decide (below p l = none) := by
  rcases dir_eq h with ⟨a, b⟩ | ⟨_, a, b, _⟩
  · rw [a, b]; rfl
  · rw [a]; simpa using b
theorem line_len : (Find.line p l).length = if (rest l).head? = some 112 then l.length + p.length + 2 else l.length + p.length + (if l.head? = some 100 ∧ below p l = none then 17 else 1) := by
  have := split_len h; unfold Find.line; split
  · simp only [List.length_append, List.length_singleton]; omega
  · have : (txt " not looked into").length = 16 := by decide
    split <;> simp only [List.length_append, List.length_singleton, List.length_nil, this] <;> omega
theorem size_eq (hp : p.length < 255) : (size x e i j).toNat = (Find.line p l).length ∧ (Find.line p l).length ≤ l.length + p.length + 17 := by
  rw [line_len h]; have a := h.path.size; have b := h.line.size; have c := h.line.le
  unfold size; rw [head_p h, head_d h, dir_none h]
  have k : ∀ n : UInt64, n.toNat < 20 → (j - i + (e - 6) + n).toNat = l.length + p.length + n.toNat := fun n hn => by rw [UInt64.toNat_add, UInt64.toNat_add, a, b]; omega
  by_cases q : (rest l).head? = some 112
  · simp only [q, decide_true, if_true]; rw [k 2 (by decide)]; exact ⟨rfl, by omega⟩
  · by_cases r : l.head? = some 100 ∧ below p l = none
    · simp only [q, r.1, r.2, decide_true, decide_false, Bool.and_self, if_true, Bool.false_eq_true, if_false, and_self]; rw [k 17 (by decide)]; exact ⟨rfl, by omega⟩
    · have : (decide (l.head? = some 100) && decide (below p l = none)) = false := by simpa using r
      simp only [q, r, this, decide_false, Bool.false_eq_true, if_false]; rw [k 1 (by decide)]; exact ⟨rfl, by omega⟩
theorem line_eq (o : List UInt8) : line x e i j o = o ++ Find.line p l := by
  obtain ⟨s1, s2⟩ := nam_eq h
  unfold line Find.line; rw [head_p h, head_d h, dir_none h]
  have t : (10 : UInt64) = (10 : UInt8).toUInt64 := rfl
  have t2 : (32 : UInt64) = (32 : UInt8).toUInt64 := rfl
  by_cases q : (rest l).head? = some 112
  · simp only [q, decide_true, if_true]; rw [copied h.path, t2, put10, copied h.line, t, put10]; simp
  · dsimp only; simp only [copied s1, copied h.path, copied s2]
    by_cases r : l.head? = some 100 ∧ below p l = none
    · simp only [q, r.1, r.2, decide_true, decide_false, Bool.and_self, if_true, Bool.false_eq_true, if_false, and_self]
      rw [lit_eq, lit_eq, t, put10, show txt " not looked into" = Step.letters 8 0x6f6f6c20746f6e20 ++ Step.letters 8 0x6f746e692064656b by decide +kernel]; simp
    · have : (decide (l.head? = some 100) && decide (below p l = none)) = false := by simpa using r
      simp only [q, r, this, decide_false, Bool.false_eq_true, if_false]; rw [t, put10]; simp
end
/-! ## All lines -/
theorem step {x : List UInt8} {e i : UInt64} {p l : Text} {ls : List Text} (hp : Seg x 6 e p) (h : Seg x i (len x) (enc (l :: ls))) (g : Good l) :
    i < len x ∧ At x e i (upto (len' x) x 10 i (len x)) p l ∧ Seg x (upto (len' x) x 10 i (len x) + 1) (len x) (enc ls) := by
  have h : Seg x i (len x) (l ++ 10 :: enc ls) := h.of_eq (by simp [enc])
  obtain ⟨h1, h2⟩ := Path.upto_eq 10 _ _ x i _ h h.fuel; rw [show (10 : UInt8).toUInt64 = 10 from rfl] at h1 h2
  have n : ∀ b ∈ l, (b != 10) = true := fun b hb => by have := g.no.1; simp only [bne_iff_ne]; rintro rfl; exact this hb
  rw [List.takeWhile_append_of_pos n, List.takeWhile_cons, if_neg (by decide), List.append_nil] at h1
  rw [List.dropWhile_append_of_pos n, List.dropWhile_cons, if_neg (by decide)] at h2
  rw [upto_same]; obtain ⟨a, b, c, _⟩ := h2.cons
  exact ⟨h.pos (by simp), ⟨hp, h1, b, g⟩, c⟩
theorem done {x : List UInt8} {i : UInt64} (h : Seg x i (len x) (enc [])) : ¬ i < len x := h.nil
theorem enc_len (ls : List Text) : ls.length ≤ (enc ls).length := by
  induction ls with | nil => simp | cons l ls ih => simp only [enc, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *; omega
section
variable {x : List UInt8} {e : UInt64} {p : Text} (hp : Seg x 6 e p) (hl : p.length < 255)
include hp hl
theorem total_le (ls : List Text) : ∀ i, Seg x i (len x) (enc ls) → (∀ l ∈ ls, Good l) → (ls.map (Find.line p)).flatten.length ≤ (enc ls).length + 271 * ls.length := by
  induction ls with
  | nil => intro i _ _; simp
  | cons l ls ih =>
    intro i h g; obtain ⟨_, a, b⟩ := step hp h (g l (by simp)); have := (size_eq a hl).2; have := ih _ b fun l h => g l (by simp [h])
    simp only [enc, List.map_cons, List.flatten_cons, List.length_append, List.flatMap_cons, List.length_cons, List.length_nil] at *; omega
theorem sum_eq (hx : x.length ≤ 2 ^ 20) (ls : List Text) : ∀ (n : Nat) (i s : UInt64), Seg x i (len x) (enc ls) → (∀ l ∈ ls, Good l) → ls.length ≤ n → s.toNat + (ls.map (Find.line p)).flatten.length < 2 ^ 40 → (sum n x e i s).toNat = s.toNat + (ls.map (Find.line p)).flatten.length := by
  induction ls with
  | nil => intro n i s h _ _ _; cases n <;> simp [sum, done h]
  | cons l ls ih =>
    intro n i s h g hn hs; obtain ⟨a, b, c⟩ := step hp h (g l (by simp)); cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.map_cons, List.flatten_cons, List.length_append] at hs ⊢; have q := (size_eq b hl).1
      rw [sum, if_pos a]; dsimp only; rw [ih n _ _ c (fun l h => g l (by simp [h])) (by simpa using hn) (by rw [Path.add _ _ (by omega)]; omega), Path.add _ _ (by omega)]; omega
theorem any_eq (ls : List Text) : ∀ (n : Nat) (i : UInt64), Seg x i (len x) (enc ls) → (∀ l ∈ ls, Good l) → ls.length ≤ n → (any n x e i == 0) = decide (ls.filterMap (below p) = []) := by
  induction ls with
  | nil => intro n i h _ _; cases n <;> simp [any, done h]
  | cons l ls ih =>
    intro n i h g hn; obtain ⟨a, b, c⟩ := step hp h (g l (by simp)); cases n with
    | zero => simp at hn
    | succ n =>
      rw [any, if_pos a]; dsimp only; rw [dir_none b, List.filterMap_cons]
      cases q : below p l with
      | none => simpa using ih n _ c (fun l h => g l (by simp [h])) (by simpa using hn)
      | some d => simp
theorem dirs_eq (ls : List Text) : ∀ (n : Nat) (i : UInt64) (o : List UInt8), Seg x i (len x) (enc ls) → (∀ l ∈ ls, Good l) → ls.length ≤ n → dirs n x e i o = o ++ enc (ls.filterMap (below p)) := by
  induction ls with
  | nil => intro n i o h _ _; cases n <;> simp [dirs, done h, enc]
  | cons l ls ih =>
    intro n i o h g hn; obtain ⟨a, b, c⟩ := step hp h (g l (by simp)); cases n with
    | zero => simp at hn
    | succ n =>
      have r := fun o => ih n _ o c (fun l h => g l (by simp [h])) (by simpa using hn)
      rw [dirs, if_pos a]; dsimp only; rw [r, r, List.filterMap_cons]
      rcases dir_eq b with ⟨q1, q2⟩ | ⟨name, q1, q2, q3⟩
      · rw [q1, q2]; rfl
      · rw [q1, if_neg (by simpa using q2), copied hp, copied q3, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, put10, show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, put10]; simp [enc]
theorem lines_eq (ls : List Text) : ∀ (n : Nat) (i r : UInt64) (o : List UInt8), Seg x i (len x) (enc ls) → (∀ l ∈ ls, Good l) → ls.length ≤ n → lines n x e i r o = o ++ Find.fit r.toNat (ls.map (Find.line p)) := by
  induction ls with
  | nil => intro n i r o h _ _; cases n <;> simp [lines, done h, Find.fit]
  | cons l ls ih =>
    intro n i r o h g hn; obtain ⟨a, b, c⟩ := step hp h (g l (by simp)); cases n with
    | zero => simp at hn
    | succ n =>
      have q := (size_eq b hl).1
      rw [lines, if_pos a]; dsimp only; rw [List.map_cons, Find.fit]
      by_cases z : size x e i (upto (len' x) x 10 i (len x)) ≤ r
      · have z' := UInt64.le_iff_toNat_le.1 z; rw [if_pos z, if_pos (by omega), ih n _ _ _ c (fun l h => g l (by simp [h])) (by simpa using hn), line_eq b, UInt64.toNat_sub_of_le _ _ z, q]; simp
      · rw [if_neg z, if_neg (by rw [UInt64.le_iff_toNat_le] at z; omega)]; simp
end
/-! ## The whole program -/
theorem fit_all (ls : List Text) : ∀ room, ls.flatten.length ≤ room → Find.fit room ls = ls.flatten := by
  induction ls with
  | nil => intro _ _; rfl
  | cons l ls ih => intro room h; simp only [List.flatten_cons, List.length_append] at h; rw [Find.fit, if_pos (by omega), ih _ (by omega)]; rfl
theorem and_iff {a b : Prop} [Decidable a] [Decidable b] : (decide a && decide b) = decide (a ∧ b) := by simp
/-- the question about the directory p: `t` is the text of `ls`, `todo` are the ones to come -/
def question (left room : Nat) (p : Text) (todo : List Text) (t : Option Text) : List UInt8 :=
  (if t.isSome then 1 else 0) :: (left / 256).toUInt8 :: left.toUInt8 :: (room / 65536).toUInt8 :: (room / 256).toUInt8 :: room.toUInt8 :: (enc (p :: todo) ++ 0 :: t.getD [])
/-- a text as `ls` gives it -/
def Lines (t : Text) : Prop := ∃ ls, t = enc ls ∧ ∀ l ∈ ls, Good l
theorem lines_enc (ls : List Text) (h : ∀ l ∈ ls, Good l) : Find.lines (enc ls) = ls := by
  have go : ∀ ls : List Text, (∀ l ∈ ls, Good l) → (enc ls).splitOn 10 = ls ++ [[]] := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons l ls ih =>
      intro h; have n : ∀ b ∈ l, (b != 10) = true := fun b hb => by have := (h l (by simp)).no.1; simp only [bne_iff_ne]; rintro rfl; exact this hb
      have e : enc (l :: ls) = l ++ 10 :: enc ls := by simp [enc]
      rw [Path.split_at, if_pos (by rw [e]; simp), e, List.takeWhile_append_of_pos n, List.dropWhile_append_of_pos n, List.takeWhile_cons, List.dropWhile_cons, if_neg (by decide), if_neg (by decide)]
      simp [ih fun l q => h l (by simp [q])]
  rw [Find.lines, go ls h, List.dropLast_concat]
theorem byte_nat (n : Nat) : (n.toUInt8.toUInt64).toNat = n % 256 := by rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_ofNat'
theorem stop_eq (x o : List UInt8) : stop x o = o ++ sayStop := by
  unfold stop; simp only [lit_eq]; rw [show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, put10, show sayStop = Step.letters 8 0x20646570706f7473 ++ Step.letters 8 0x6f6d203a65726568 ++ Step.letters 8 0x206e616874206572 ++ Step.letters 8 0x6220303030303035 ++ Step.letters 8 0x726f202c73657479 ++ Step.letters 8 0x6964203030303120 ++ Step.letters 8 0x6569726f74636572 ++ Step.letters 8 0x73 ++ [10] by decide +kernel]
  simp
theorem lost_eq {x e p} (h : Seg x 6 e p) (o : List UInt8) : lost x e o = o ++ (p ++ sayNot) := by
  unfold lost; simp only [lit_eq, copied h]; rw [show (10 : UInt64) = (10 : UInt8).toUInt64 from rfl, put10, show sayNot = Step.letters 8 0x6f6f6c20746f6e20 ++ Step.letters 8 0x6f746e692064656b ++ Step.letters 8 0x746f6e6e6163203a ++ Step.letters 8 0x6e65706f20656220 ++ Step.letters 8 0x7420726f202c6465 ++ Step.letters 8 0x6f6f742073656b61 ++ Step.letters 8 0x676e6f6c20 ++ [10] by decide +kernel]
  simp
/-- **what the program writes is `one` of the specification** -/
theorem m_eq (left room : Nat) (p : Text) (todo : List Text) (t : Option Text) (h1 : left < 65536) (h2 : room < 2 ^ 24) (hp : p.length < 255) (np : 10 ∉ p) (nt : ∀ q ∈ p :: todo, 0 ∉ q) (ht : ∀ u, t = some u → Lines u)
    (hx : (question left room p todo t).length ≤ 2 ^ 20) : m (question left room p todo t) = enc (Find.one left room p todo t).1 ++ [0] ++ (Find.one left room p todo t).2 := by
  generalize hX : question left room p todo t = x at hx
  have hx32 : x.length < 2 ^ 32 := by omega
  have all := (Seg.all x hx32).of_eq (hX.symm.trans rfl)
  obtain ⟨_, r0, a1, _⟩ := all.cons; obtain ⟨_, r1, a2, _⟩ := a1.cons; obtain ⟨_, r2, a3, _⟩ := a2.cons; obtain ⟨_, r3, a4, _⟩ := a3.cons; obtain ⟨_, r4, a5, _⟩ := a4.cons; obtain ⟨_, r5, a6, _⟩ := a5.cons
  simp only [show (0 : UInt64) + 1 = 1 from rfl, show (1 : UInt64) + 1 = 2 from rfl, show (2 : UInt64) + 1 = 3 from rfl, show (3 : UInt64) + 1 = 4 from rfl, show (4 : UInt64) + 1 = 5 from rfl, show (5 : UInt64) + 1 = 6 from rfl] at *
  have b1 : Seg x 6 (len x) (p ++ 10 :: (enc todo ++ 0 :: t.getD [])) := a6.of_eq (by simp [enc])
  obtain ⟨e1, e2⟩ := Path.upto_eq 10 _ _ x 6 _ b1 b1.fuel; rw [show (10 : UInt8).toUInt64 = 10 from rfl] at e1 e2
  have n : ∀ b ∈ p, (b != 10) = true := fun b hb => by simp only [bne_iff_ne]; rintro rfl; exact np hb
  rw [List.takeWhile_append_of_pos n, List.takeWhile_cons, if_neg (by decide), List.append_nil] at e1
  rw [List.dropWhile_append_of_pos n, List.dropWhile_cons, if_neg (by decide)] at e2
  generalize hE : Path.upto (len' x) x 10 6 (len x) = e at e1 e2
  obtain ⟨_, _, c1, c1n⟩ := e2.cons
  have e2 : Seg x e (len x) ((10 :: enc todo) ++ 0 :: t.getD []) := e2
  obtain ⟨f1, f2⟩ := Path.upto_eq 0 _ _ x e _ e2 e2.fuel; rw [show (0 : UInt8).toUInt64 = 0 from rfl] at f1 f2
  have n0 : ∀ b ∈ (10 :: enc todo : Text), (b != 0) = true := fun b hb => by
    simp only [bne_iff_ne]; rintro rfl; rcases List.mem_cons.1 hb with z | z
    · cases z
    · obtain ⟨q, q1, q2⟩ := List.mem_flatMap.1 z; rcases List.mem_append.1 q2 with q2 | q2
      · exact nt q (by simp [q1]) q2
      · simp at q2
  rw [List.takeWhile_append_of_pos n0, List.takeWhile_cons, if_neg (by decide), List.append_nil] at f1
  rw [List.dropWhile_append_of_pos n0, List.dropWhile_cons, if_neg (by decide)] at f2
  generalize hF : Path.upto (len' x) x 0 e (len x) = f at f1 f2
  obtain ⟨_, _, g1, _⟩ := f1.cons; obtain ⟨_, _, g2, _⟩ := f2.cons
  have hl : (rd x 1 * 256 + rd x 2).toNat = left := by rw [r1, r2, UInt64.toNat_add, UInt64.toNat_mul, byte_nat, byte_nat]; simp only [UInt64.reduceToNat]; omega
  have hr : (rd x 3 * 65536 + rd x 4 * 256 + rd x 5).toNat = room := by rw [r3, r4, r5, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, byte_nat, byte_nat, byte_nat]; simp only [UInt64.reduceToNat]; omega
  have z0 : ∀ o : List UInt8, put o 0 = o ++ [0] := fun o => put10 o 0
  have em : (e + 1 == f) = decide (todo = []) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, g1.empty_iff]; cases todo <;> simp [enc]
  have l0 : decide (0 < rd x 1 * 256 + rd x 2) = decide (0 < left) := by rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hl]; rfl
  unfold m; dsimp only; rw [upto_same, hE, hF, l0, em]; generalize rd x 3 * 65536 + rd x 4 * 256 + rd x 5 = R at hr
  cases t with
  | none =>
    have w : (p ++ sayNot).length = p.length + 54 := by rw [List.length_append, show sayNot.length = 54 by decide +kernel]
    have k : (e - 6 + 54 ≤ R) = (p.length + 54 ≤ room) := by rw [UInt64.le_iff_toNat_le, hr, UInt64.toNat_add, e1.size]; simp only [UInt64.reduceToNat]; congr 1; omega
    rw [if_pos (by rw [r0]; rfl)]; simp only [k, copied g1, z0, lost_eq e1, stop_eq, Find.one, List.append_nil, List.flatten_cons, List.flatten_nil, w, Find.fit]
    by_cases q : p.length + 54 ≤ room
    · by_cases v : 0 < left ∨ todo = []
      · rw [if_pos q, if_pos (by simpa using v), if_pos ⟨q, v.symm⟩]; simp
      · rw [if_pos q, if_neg (by simpa using v), if_neg (fun z => v z.2.symm), if_pos q]; simp [enc]
    · rw [if_neg q, if_neg (fun z => q z.1), if_neg q]; simp [enc]
  | some u =>
    obtain ⟨ls, rfl, g⟩ := ht u rfl
    have g2 : Seg x (f + 1) (len x) (enc ls) := g2
    have fu : ls.length ≤ len' x := Nat.le_trans (enc_len ls) g2.fuel
    have bd := total_le e1 hp ls _ g2 g; have := g2.le; have := enc_len ls
    have su := sum_eq e1 hp hx ls (len' x) (f + 1) 0 g2 g fu (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat, Nat.zero_add] at su
    have k : decide (sum (len' x) x e (f + 1) 0 ≤ R) = decide ((ls.map (Find.line p)).flatten.length ≤ room) := by rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hr, su]
    rw [if_neg (by rw [r0]; simp)]
    simp only [k, any_eq e1 hp ls _ _ g2 g fu, copied g1, z0, dirs_eq e1 hp ls _ _ _ g2 g fu, lines_eq e1 hp ls _ _ _ _ g2 g fu, hr, stop_eq, Find.one, lines_enc ls g, List.append_eq_nil_iff]
    by_cases v : (ls.map (Find.line p)).flatten.length ≤ room ∧ ((todo = [] ∧ ls.filterMap (below p) = []) ∨ 0 < left)
    · rw [if_pos (by simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨v.1, v.2.symm⟩), if_pos v, fit_all _ _ v.1]; simp [enc]
    · rw [if_neg (by simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact fun z => v ⟨z.1, z.2.symm⟩), if_neg v]; simp [enc]
/-! ## The loop of start/find.h -/
/-- `todo`: paths, each with a newline. The program is started for the first one; what it writes begins with the ones to come, up to the 0. -/
def loop (ls : Text → Option Text) (slow : Nat → Bool) : Nat → Nat → List UInt8 → List UInt8
  | _, _, [] => []
  | 0, _, _ => []
  | n + 1, room, todo =>
    let t := Find.small (if slow n then none else ls (todo.takeWhile (· != 10)))
    let o := m ((if t.isSome then 1 else 0) :: (n / 256).toUInt8 :: n.toUInt8 :: (room / 65536).toUInt8 :: (room / 256).toUInt8 :: room.toUInt8 :: (todo ++ 0 :: t.getD []))
    let piece := (o.dropWhile (· != 0)).drop 1
    piece ++ loop ls slow n (room - piece.length) (o.takeWhile (· != 0))
def Visible (t : Text) : Prop := ∀ c ∈ t, 32 ≤ c ∧ c < 127
theorem Visible.no {t : Text} (h : Visible t) : 10 ∉ t ∧ 0 ∉ t := ⟨fun q => absurd (h _ q).1 (by decide), fun q => absurd (h _ q).1 (by decide)⟩
theorem cut_len (l : Text) (h : 32 ∈ l) : l.length = (l.takeWhile (· ≠ 32)).length + 1 + (rest l).length := by
  have a := congrArg List.length (List.takeWhile_append_dropWhile (p := (· != 32)) (l := l)); rw [List.length_append, Path.drop_cut, if_pos h, List.length_cons] at a
  unfold rest; rw [ne8]; omega
theorem below_is {p l c : Text} (h : below p l = some c) (g : Good l) (hp : Visible p) (h0 : p ≠ []) : Visible c ∧ c.length ≤ 190 ∧ c.length + 1 ≤ (Find.line p l).length ∧ 2 ≤ c.length ∧ c.getLast? = some 47 := by
  have k := cut_len l g.2; unfold below at h; dsimp only at h; split at h
  · rename_i q; cases h
    have tl := (List.takeWhile_sublist (l := rest l) (fun b : UInt8 => decide (b ≠ 47))).length_le
    have dn : (l.takeWhile (· ≠ 32)) ≠ [] := by
      intro z; cases l with | nil => simp at q | cons b t => rw [List.takeWhile_cons] at z; have := q.1; simp at this; subst this; simp at z
    have := List.length_pos_iff.2 dn
    refine ⟨fun c hc => ?_, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, by simp⟩
    · simp only [List.mem_append, List.mem_singleton] at hc; rcases hc with (hc | hc) | rfl
      · exact hp c hc
      · exact g.1 c ((List.dropWhile_sublist _).subset ((List.drop_sublist _ _).subset ((List.takeWhile_sublist _).subset hc)))
      · decide
    · unfold Find.line; split <;> simp only [List.length_append, List.length_singleton] <;> omega
    · have := List.length_pos_iff.2 h0; simp only [List.length_append, List.length_singleton]; omega
  · cases h
theorem news_len (p : Text) (hp : Visible p) (h0 : p ≠ []) (xs : List Text) : (∀ l ∈ xs, Good l) → (enc (xs.filterMap (below p))).length ≤ (xs.map (Find.line p)).flatten.length := by
  induction xs with
  | nil => intro _; simp [enc]
  | cons l xs ih =>
    intro g; have a := ih fun l h => g l (by simp [h])
    rw [List.filterMap_cons, List.map_cons, List.flatten_cons, List.length_append]
    cases z : below p l with
    | none => dsimp only; omega
    | some c =>
      have b := (below_is z (g l (by simp)) hp h0).2.2.1
      have e : (enc (c :: xs.filterMap (below p))).length = c.length + 1 + (enc (xs.filterMap (below p))).length := by simp [enc]; omega
      dsimp only; omega
def news (p : Text) : Option Text → List Text | none => [] | some t => (Find.lines t).filterMap (below p)
def rows (p : Text) : Option Text → List Text | none => [p ++ sayNot] | some t => (Find.lines t).map (Find.line p)
theorem one_is (n room : Nat) (p : Text) (todo : List Text) (t : Option Text) : Find.one n room p todo t =
    if (rows p t).flatten.length ≤ room ∧ (todo ++ news p t = [] ∨ 0 < n) then (todo ++ news p t, (rows p t).flatten) else ([], Find.fit room (rows p t) ++ sayStop) := by cases t <;> rfl
/-- a path that may come -/
def Path (vs : List Volumes.Volume) (p : Text) : Prop := Visible p ∧ p.length < 255 ∧ p.getLast? = some 47 ∧ (Volumes.alone vs = true ∨ p ≠ txt "/")
theorem fit_len (ls : List Text) : ∀ room, (Find.fit room ls).length ≤ room := by
  induction ls with
  | nil => intro room; simp [Find.fit]
  | cons l t ih => intro room; rw [Find.fit]; split
                   · have := ih (room - l.length); rw [List.length_append]; omega
                   · simp
/-- one directory for `find`: the program gives what the specification says, and what is to come is fine -/
theorem one_ok (vs : List Volumes.Volume) (n room : Nat) (p : Text) (todo : List Text) (t : Option Text) (hn : n < 1000) (ht : ∀ q ∈ p :: todo, Path vs q) (hs : (enc (p :: todo)).length + room ≤ 501000) (st : ∀ u, t = some u → Lines u ∧ u.length ≤ 500000) :
    (∀ q ∈ (Find.one n room p todo t).1, Path vs q) ∧ (enc (Find.one n room p todo t).1).length + (room - (Find.one n room p todo t).2.length) ≤ (enc (p :: todo)).length + room ∧
    (question n room p todo t).length ≤ 2 ^ 20 ∧ m (question n room p todo t) = enc (Find.one n room p todo t).1 ++ [0] ++ (Find.one n room p todo t).2 ∧ (n = 0 → (Find.one n room p todo t).1 = []) ∧
    (Find.one n room p todo t).2.length ≤ room + 58 ∧ ((Find.one n room p todo t).1 ≠ [] → (Find.one n room p todo t).2.length ≤ room) := by
  have hp := ht p (by simp); have nn := hp.1.no; have hp0 := hp.2.2.1
  have ne : enc (p :: todo) = p ++ 10 :: enc todo := by simp [enc]
  have em : ∀ q ∈ (Find.one n room p todo t).1, Path vs q := by
    intro q hq; rw [one_is] at hq; split at hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact ht q (by simp [hq])
      · cases t with
        | none => simp [news] at hq
        | some u =>
          obtain ⟨xs, rfl, g⟩ := (st u rfl).1; unfold news at hq; dsimp only at hq; rw [lines_enc xs g] at hq; obtain ⟨l, l1, l2⟩ := List.mem_filterMap.1 hq
          obtain ⟨k1, k2, _, k4, k5⟩ := below_is l2 (g l l1) hp.1 (by rintro rfl; simp at hp0)
          exact ⟨k1, by omega, k5, .inr (by rintro rfl; revert k4; decide)⟩
    · simp at hq
  have sz : (enc (Find.one n room p todo t).1).length + (room - (Find.one n room p todo t).2.length) ≤ (enc (p :: todo)).length + room := by
    have ea : ∀ a b : List Text, enc (a ++ b) = enc a ++ enc b := fun a b => by simp [enc]
    rw [one_is]; split
    · rename_i q; dsimp only; rw [ea, List.length_append, ne, List.length_append, List.length_cons]
      have : (enc (news p t)).length ≤ (rows p t).flatten.length := by
        cases t with
        | none => simp [enc, news]
        | some u =>
          obtain ⟨xs, rfl, g⟩ := (st u rfl).1; unfold news rows; dsimp only; rw [lines_enc xs g]
          exact news_len p hp.1 (by rintro rfl; simp at hp0) xs g
      omega
    · simp only [enc, List.flatMap_nil, List.length_nil]; omega
  have qs : (question n room p todo t).length ≤ 2 ^ 20 := by
    have : (t.getD []).length ≤ 500000 := by cases t with | none => simp | some u => exact (st u rfl).2
    simp only [question, List.length_cons, List.length_append]; omega
  refine ⟨em, sz, qs, m_eq n room p todo t (by omega) (by omega) hp.2.1 nn.1 (fun q hq => (ht q hq).1.no.2) (fun u hu => (st u hu).1) qs, fun h0 => ?_, ?_, fun h => ?_⟩
  · subst h0; rw [one_is]; split
    · rename_i q; exact q.2.resolve_right (by omega)
    · rfl
  · rw [one_is]; split
    · rename_i q; exact Nat.le_trans q.1 (by omega)
    · rw [List.length_append, show sayStop.length = 58 by decide]; have := fit_len (rows p t) room; omega
  · rw [one_is] at h ⊢; split at h
    · rename_i q; rw [if_pos q]; exact q.1
    · exact absurd rfl h
theorem loop_eq (vs : List Volumes.Volume) (ls : Text → Option Text) (slow : Nat → Bool) (hls : ∀ p, Path vs p → ∀ u, ls p = some u → Lines u) (n : Nat) : ∀ (room : Nat) (todo : List Text), n ≤ 1000 → (∀ p ∈ todo, Path vs p) → (enc todo).length + room ≤ 501000 →
    loop ls slow n room (enc todo) = Find.walk ls slow n room todo := by
  induction n with
  | zero => intro room todo _ _ _; cases todo with
            | nil => rfl
            | cons p t => cases h : enc (p :: t) <;> rfl
  | succ n ih =>
    intro room todo hn ht hs
    cases todo with
    | nil => rfl
    | cons p todo =>
      have hp := ht p (by simp); have nn := hp.1.no; have hp0 := hp.2.2.1
      have ne : enc (p :: todo) = p ++ 10 :: enc todo := by simp [enc]
      have tk : (enc (p :: todo)).takeWhile (· != 10) = p := by
        rw [ne, List.takeWhile_append_of_pos (fun b hb => by simp only [bne_iff_ne]; rintro rfl; exact nn.1 hb), List.takeWhile_cons, if_neg (by decide), List.append_nil]
      have un : loop ls slow (n + 1) room (enc (p :: todo)) =
          (let t := Find.small (if slow n then none else ls p); let o := m (question n room p todo t); let piece := (o.dropWhile (· != 0)).drop 1; piece ++ loop ls slow n (room - piece.length) (o.takeWhile (· != 0))) := by
        cases h : enc (p :: todo) with
        | nil => rw [ne] at h; simp at h
        | cons a b => rw [loop]; · rw [← h, tk]; rfl
                      · simp
      rw [un, Find.walk]; dsimp only
      generalize ht' : Find.small (if slow n then none else ls p) = t
      have st : ∀ u, t = some u → Lines u ∧ u.length ≤ 500000 := by
        rintro u rfl; unfold Find.small at ht'; obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 ht'
        split at a
        · cases a
        · exact ⟨hls p hp u a, by simpa using b⟩
      obtain ⟨em, sz, _, e, _⟩ := one_ok vs n room p todo t (by omega) ht hs st
      have n0 : ∀ b ∈ enc (Find.one n room p todo t).1, (b != 0) = true := fun b hb => by
        simp only [bne_iff_ne]; rintro rfl; obtain ⟨q, q1, q2⟩ := List.mem_flatMap.1 hb; rcases List.mem_append.1 q2 with q2 | q2
        · exact (em q q1).1.no.2 q2
        · simp at q2
      have t1 : (m (question n room p todo t)).takeWhile (· != 0) = enc (Find.one n room p todo t).1 := by rw [e, List.append_assoc, List.takeWhile_append_of_pos n0]; simp
      have t2 : ((m (question n room p todo t)).dropWhile (· != 0)).drop 1 = (Find.one n room p todo t).2 := by rw [e, List.append_assoc, List.dropWhile_append_of_pos n0]; simp
      rw [t1, t2, ih _ _ (by omega) em (by omega)]
/-! ## What `ls` gives are such lines -/
theorem Lines.append {a b : Text} (h : Lines a) (h' : Lines b) : Lines (a ++ b) := by
  obtain ⟨x, rfl, h1⟩ := h; obtain ⟨y, rfl, h2⟩ := h'; exact ⟨x ++ y, by simp [enc], fun l hl => by rcases List.mem_append.1 hl with h | h; exact h1 l h; exact h2 l h⟩
theorem Lines.one {t : Text} (h : Good t) : Lines (t ++ [10]) := ⟨[t], by simp [enc], fun l hl => by rw [List.mem_singleton.1 hl]; exact h⟩
theorem entry_good (more : Bool) (e : List UInt8) : Lines (Dir.lineOf more e) := by
  obtain ⟨t, h1, h2⟩ := Entries.line_visible more e; rw [h1]; refine .one ⟨h2, ?_⟩
  have : 32 ∈ Dir.lineOf more e := by unfold Dir.lineOf; split <;> simp [show txt "dir " = [100, 105, 114, 32] by decide, show txt " " = [32] by decide]
  rw [h1] at this; simpa using this
theorem tell_good (es : List (List UInt8)) : ∀ n k lost, Lines (Dir.tell n k lost es) := by
  induction es with
  | nil =>
    intro n k lost; rw [Dir.tell]; split
    · exact ⟨[], rfl, by simp⟩
    · refine .one ⟨fun c hc => ?_, by simp [show txt " pieces of long names belong to nothing" = 32 :: txt "pieces of long names belong to nothing" by decide]⟩
      rcases List.mem_append.1 hc with h | h
      · have := digits_small _ c h; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
      · exact (by decide : ∀ c ∈ txt " pieces of long names belong to nothing", 32 ≤ c ∧ c < 127) c h
  | cons e es ih =>
    intro n k lost; rw [Dir.tell]
    repeat' split
    all_goals first | exact ih _ _ _ | exact (entry_good _ _).append (ih _ _ _)
theorem last_number (p : Text) (h : p.getLast? = some 47) (h0 : (Volumes.number p).2 ≠ []) : (Volumes.number p).2.getLast? = some 47 := by
  have k : ∃ a, p = a ++ (Volumes.number p).2 := by
    unfold Volumes.number; split
    · rename_i d t; split
      · exact ⟨[d, 58], rfl⟩
      · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩
  obtain ⟨a, e⟩ := k; rw [e, List.getLast?_append] at h; cases q : (Volumes.number p).2.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 q) h0
  | some c => rw [q] at h; simpa using h
theorem look_good (vs : List Volumes.Volume) (p : Text) (hp : Path vs p) (u : Text) (h : Volumes.look vs p = some u) : Lines u := by
  unfold Volumes.look at h; rw [if_neg (fun z => hp.2.2.2.elim (fun a => by rw [z.2] at a; cases a) fun w => w z.1)] at h
  obtain ⟨⟨k, d, l⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨D, _, h⟩ := Option.bind_eq_some_iff.1 h
  have dt : d = true := by
    unfold Volumes.meaning at h1; dsimp only at h1
    generalize (if (Volumes.number p).1 = 0 ∧ vs.length = 1 then 1 else (Volumes.number p).1) = W at h1
    split at h1
    · cases h1
    · rename_i z; rw [if_pos (last_number p hp.2.2.1 (fun q => z (.inr (.inr q))))] at h1; obtain ⟨_, _, z⟩ := Option.map_eq_some_iff.1 h1; cases z; rfl
  subst dt; split at h
  · rw [if_pos rfl] at h; unfold Dir.listing at h; obtain ⟨es, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact tell_good es 0 0 0
  · cases h
/-- **`find`**: the loop of start/find.h, as defined here, with what `ls` gives, is the specification -/
theorem find_shows (vs : List Volumes.Volume) (lost : Text → Bool) (slow : Text → Nat → Bool) (path : Text) (hp : path.length < 255) (hv : Visible path) (h2 : 2 ≤ path.length ∧ path.drop (path.length - 2) = txt "//") :
    Volumes.disk vs lost slow path = if lost path then none else if path = txt "//" ∧ Volumes.alone vs = false then some (Volumes.list vs) else (Volumes.look vs path.dropLast).map fun _ => loop (Volumes.look vs) (slow path) 1000 500000 (path.dropLast ++ [10]) := by
  unfold Volumes.disk; rw [if_pos h2]; split
  · rfl
  by_cases q : path = txt "//" ∧ Volumes.alone vs = false
  · rw [if_pos q, if_pos q]
  rw [if_neg q, if_neg q]
  obtain ⟨a, rfl⟩ : ∃ a, path = a ++ [47, 47] := ⟨path.take (path.length - 2), by have := List.take_append_drop (path.length - 2) path; rw [h2.2] at this; exact this.symm⟩
  have dl : (a ++ [47, 47]).dropLast = a ++ [47] := by rw [show a ++ [47, 47] = (a ++ [47]) ++ [47] by simp, List.dropLast_concat]
  rw [dl]; congr 1; funext _; unfold Find.all
  have := loop_eq vs (Volumes.look vs) (slow (a ++ [47, 47])) (look_good vs) 1000 500000 [a ++ [47]] (by omega) (fun p h => by
    rw [List.mem_singleton.1 h]; refine ⟨fun c hc => hv c ?_, by simp at hp ⊢; omega, by simp, ?_⟩
    · simp at hc ⊢; rcases hc with h | h <;> simp [h]
    · by_cases v : Volumes.alone vs = true
      · exact .inl v
      · refine .inr fun z => q ⟨?_, by simpa using v⟩
        have : a = [] := by have := congrArg List.length z; simp [show (txt "/").length = 1 by decide] at this; exact this
        subst this; decide) (by simp [enc] at hp ⊢; omega)
  rw [← this]; simp [enc]
end Tree
