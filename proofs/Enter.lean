-- SPDX-License-Identifier: GPL-2.0-only
import Letters
/-! # From the Enter key to the rights
`typed_line`: three rounds after Enter the rights are given that the line means (spec/Typing.lean), or the prompt is back. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Space Rights Layout)
/-! ## nano's `words` -/
theorem go_app (n : Nat) : ∀ (x : List UInt8) (i y : UInt64) (o w l : List UInt8), Here x i l → l.length < n → y = (if w = [] then 0 else 1) → Words.go n x i y (o ++ w) = o ++ joined (Sandbox.words l w) := by
  induction n with
  | zero => intro x i y o w l _ h; omega
  | succ n ih =>
    intro x i y o w l h hn hy
    have il : i < len x ↔ 0 < l.length := by
      have a := h.len; have b := h.2.2; unfold len; rw [UInt64.lt_iff_toNat_lt, show x.length.toUInt64.toNat = x.length % 18446744073709551616 from UInt64.toNat_ofNat']; omega
    cases l with
    | nil =>
      rw [Words.go, if_neg (by rw [il]; simp), Sandbox.words]; by_cases e : w = []
      · subst e; subst hy; simp [joined]
      · rw [if_neg e] at hy; subst hy; rw [if_neg e, if_pos (by decide)]; simp [joined, put]
    | cons c l =>
      rw [Words.go, if_pos (il.2 (by simp)), h.head, Sandbox.words]
      have c32 : ((c.toUInt64 == 32) = true) ↔ c = 32 := byte_is c 32 (by decide)
      by_cases e : c = 32
      · rw [if_pos (c32.2 e), if_pos e]; by_cases e2 : w = []
        · subst e2; subst hy; rw [if_neg (by decide), if_pos rfl]; have := ih x (i + 1) 0 o [] l h.next (by simpa using hn) rfl; rw [List.append_nil] at this ⊢; exact this
        · rw [if_neg e2] at hy; subst hy; rw [if_pos (by decide), if_neg e2]
          have := ih x (i + 1) 0 (o ++ w ++ [0]) [] l h.next (by simpa using hn) rfl; rw [List.append_nil] at this
          rw [show put (o ++ w) 0 = o ++ w ++ [0] from rfl, this]; simp [joined]
      · have e' : ¬ (c.toUInt64 == 32) = true := mt c32.1 e
        rw [if_neg e', if_neg e]; have := ih x (i + 1) 1 o (w ++ [c]) l h.next (by simpa using hn) (by simp)
        rw [← this]; congr 1; simp [put]
/-- `words` cuts the line at its spaces, and puts a 0 behind each word, and one more -/
theorem words_ok (l : List UInt8) (h : l.length < 4096) : Words.m l = joined (Sandbox.words l []) ++ [0] := by
  unfold Words.m; have := go_app 4096 l 0 0 [] [] l ⟨rfl, by simp, by omega⟩ h rfl
  rw [List.nil_append, List.nil_append] at this; rw [this]; rfl
theorem words_plain (l : List UInt8) : ∀ (w : List UInt8), 0 ∉ l → 0 ∉ w → w.length + l.length < 256 → (∀ v ∈ Sandbox.words l w, Plain v) ∧ ((joined (Sandbox.words l w)).length ≤ w.length + l.length + 1) := by
  induction l with
  | nil => intro w _ hw n; rw [Sandbox.words]; split
           · exact ⟨by simp, by simp [joined]⟩
           · rename_i e; exact ⟨by simp only [List.mem_singleton, forall_eq]; exact ⟨e, hw, by simpa using n⟩, by simp [joined]⟩
  | cons c l ih =>
    intro w hl hw n; have hl' : 0 ∉ l := fun m => hl (by simp [m]); have c0 : c ≠ 0 := fun e => hl (by simp [e]); rw [List.length_cons] at n ⊢
    rw [Sandbox.words]; split
    · obtain ⟨i1, i2⟩ := ih [] hl' (by simp) (by simp; omega); simp only [List.length_nil, Nat.zero_add] at i2; split
      · exact ⟨i1, by omega⟩
      · rename_i e; exact ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨⟨e, hw, by omega⟩, i1⟩, by simp only [joined, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at i2 ⊢; omega⟩
    · obtain ⟨i1, i2⟩ := ih (w ++ [c]) hl' (by simp [hw, Ne.symm c0]) (by simp; omega); exact ⟨i1, by simp at i2 ⊢; omega⟩
/-! ## Two rounds -/
section
variable {x o : List UInt8} {s : State} {Q R : Mem → Prop}
theorem zer_st {a n : UInt64} (h : After o s (fun t => Q t.mem)) (e8 : n.toNat % 4294967296 % 8 = 0) (g : ∀ (m m' : Mem), Q m → (∀ (i : Nat), (i < a.toNat % 4294967296 ∨ a.toNat % 4294967296 + n.toNat % 4294967296 ≤ i) → m' i = m i) → (∀ (i : Nat), i < n.toNat % 4294967296 → m' (a.toNat % 4294967296 + i) = 0) → R m') :
    After (zer x a n o) s (fun t => R t.mem) := by
  unfold zer; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, h1⟩
  all_goals first | (exfalso; revert e; decide) | skip
  · obtain ⟨h1, h2⟩ := h1 e8; exact g _ _ q h1 h2
/-- a program of nano that is not `sys`: `words`, or another, of which nothing is said here -/
theorem prog_st {k n : UInt64} (hk : k = 1 ∨ k = 2) (h : After o s (fun t => Q t.mem)) (g : ∀ (m m' : Mem) (out : List UInt8), Q m → (k = 2 → out = Words.m (slice m 0 (n.toNat % 4294967296))) → out.length ≤ 16777216 → (∀ (i : Nat), i < out.length → m' (0x200000 + i) = out.getD i 0) → n8 m' (CEL + 8) = out.length → (∀ (i : Nat), (i < 0x200000 ∨ 0x1200000 ≤ i) → (i < CEL + 8 ∨ CEL + 16 ≤ i) → m' i = m i) → R m') :
    After (run x k n o) s (fun t => R t.mem) := by
  unfold run; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, ⟨out, h1, _, _, h2, _, h3, h4, _⟩, h5⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  · rcases hk with rfl | rfl <;> exact absurd e (by decide)
  · exact g _ _ out q (fun e => h2 (by rw [e]; rfl)) h1 h3 (n8_poke h4 (by omega)) h5
theorem print_st {a b c : UInt64} (h : After o s (fun t => Q t.mem)) : After (rcd x 8 a b c o) s (fun t => Q t.mem) := by
  refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  · rw [e]; exact q
theorem load_st {b : UInt64} (h : After o s (fun t => Q t.mem ∧ t.disk = s.disk)) (g : ∀ (m m' : Mem), Q m → (∀ (i : Nat), (i < BLK ∨ BLK + 512 ≤ i) → m' i = m i) → (∀ (i : Nat), i < 512 → m' (BLK + i) = (s.disk ((_root_.Sys.g x 9).toNat % 4294967296) b.toNat).getD i 0) → R m') : After (load x b o) s (fun t => R t.mem) := by
  unfold load; refine after_rcd h fun t u q ob => ?_
  rcases ob with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  have e : b.toNat % 4294967296 + 4294967296 * ((b >>> 32).toNat % 4294967296) = b.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := b.toNat_lt; omega
  rw [e, q.2] at h2; exact g _ _ q.1 h1 h2
theorem disk_st {k a b c : UInt64} (h : After o s (fun t => t.disk = s.disk)) (hk : k.toNat % 4294967296 ≠ 6) : After (rcd x k a b c o) s (fun t => t.disk = s.disk) :=
  after_rcd h fun t u q ob => (funext fun e => funext fun b => other_blocks ob e b fun h => absurd h hk).trans q
/-- the last step: what the next round sees -/
theorem nxt_st {f a n : UInt64} (hn : n.toNat ≤ 1048576) (ha : (n.toNat = 0) ∨ ((2097152 ≤ a.toNat) ∧ (a.toNat + n.toNat ≤ 4294967296) ∧ (a.toNat + n.toNat ≤ CEL + 32 ∨ CEL + 40 ≤ a.toNat))) (h : After o s (fun t => Q t.mem)) :
    After (nxt x f a n o) s (fun t => ∃ (m : Mem), (Q m) ∧ (n8 t.mem (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), 512 + n.toNat ≤ i → (i < CEL + 32 ∨ CEL + 40 ≤ i) → t.mem i = m i) ∧ (t.next = slice t.mem 0 (512 + n.toNat)) ∧ (∀ (i : Nat), i < n.toNat → t.mem (512 + i) = m (a.toNat + i))) := by
  have en : (512 + n).toNat = 512 + n.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have h2 := pk_st (x := x) (a := cEL x + 8 * 4) (v := f) (Q := Q) (R := fun m' => ∃ (m : Mem), (Q m) ∧ (n8 m' (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), (i < CEL + 32 ∨ CEL + 40 ≤ i) → m' i = m i)) h fun m m' q e v => ⟨m, q, v, e⟩
  have h3 := cp_st (x := x) (a := cEL x) (b := 0) (n := 512) (Q := fun m' => ∃ (m : Mem), (Q m) ∧ (n8 m' (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), (i < CEL + 32 ∨ CEL + 40 ≤ i) → m' i = m i)) (R := fun m' => ∃ (m : Mem), (Q m) ∧ (n8 m' (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), 512 ≤ i → (i < CEL + 32 ∨ CEL + 40 ≤ i) → m' i = m i)) h2 fun m1 m' ⟨m, q, v, k⟩ e _ => ⟨m, q, (n8_congr fun j hj => e _ (by simp [CEL]; omega)).trans v, fun i h1 h2 => (e i (by simp; omega)).trans (k i h2)⟩
  have na : n.toNat % 4294967296 = n.toNat := by omega
  have aa : a.toNat % 4294967296 + n.toNat = a.toNat + n.toNat ∨ n.toNat = 0 := by omega
  have h4 := cp_st (x := x) (a := a) (b := 512) (n := n) (Q := fun m' => ∃ (m : Mem), (Q m) ∧ (n8 m' (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), 512 ≤ i → (i < CEL + 32 ∨ CEL + 40 ≤ i) → m' i = m i)) (R := fun m' => ∃ (m : Mem), (Q m) ∧ (n8 m' (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), 512 + n.toNat ≤ i → (i < CEL + 32 ∨ CEL + 40 ≤ i) → m' i = m i) ∧ (∀ (i : Nat), i < n.toNat → m' (512 + i) = m (a.toNat + i))) h3 fun m1 m' ⟨m, q, v, k⟩ e g => by
    rw [na] at e g; simp only [UInt64.reduceToNat, Nat.reduceMod] at e g
    refine ⟨m, q, (n8_congr fun j hj => e _ (by unfold CEL; omega)).trans v, fun i h1 h2 => (e i (by omega)).trans (k i (by omega) h2), fun i hi => ?_⟩
    rw [g i hi, show a.toNat % 4294967296 + i = a.toNat + i by omega]; exact k _ (by omega) (by omega)
  unfold nxt; refine after_mono (run_st (Q := fun m' => ∃ (m : Mem), (Q m) ∧ (n8 m' (CEL + 32) = f.toNat) ∧ (∀ (i : Nat), 512 + n.toNat ≤ i → (i < CEL + 32 ∨ CEL + 40 ≤ i) → m' i = m i) ∧ (∀ (i : Nat), i < n.toNat → m' (512 + i) = m (a.toNat + i))) h4) ?_
  rintro t ⟨⟨m, q, v, k, c⟩, nx⟩; rw [en, Nat.mod_eq_of_lt (by omega)] at nx; exact ⟨m, q, v, k, nx, c⟩
def LIN : Nat := 0x1321000
def OUT : Nat := 0x200000
/-- the letters of the line, as they stand before Enter -/
def lineOf (s : State) : List UInt8 := slice s.mem LIN (n8 s.mem (CEL + 96))
theorem m_3 (h : (g x 4).toNat = 3) : m x = key x [] := by
  unfold m; dsimp only; rw [show g x 4 = 3 from UInt64.toNat_inj.1 h, if_neg (show ¬ ((3 : UInt64) == 8) = true by decide), if_neg (show ¬ ((3 : UInt64) == 11) = true by decide), if_neg (show ¬ ((3 : UInt64) == 12) = true by decide), if_neg (show ¬ ((3 : UInt64) == 10) = true by decide), if_pos (show ((3 : UInt64) == 3) = true by decide)]
theorem m_4 (h : (g x 4).toNat = 4) : m x = line x [] := by
  unfold m; dsimp only; rw [show g x 4 = 4 from UInt64.toNat_inj.1 h, if_neg (show ¬ ((4 : UInt64) == 8) = true by decide), if_neg (show ¬ ((4 : UInt64) == 11) = true by decide), if_neg (show ¬ ((4 : UInt64) == 12) = true by decide), if_neg (show ¬ ((4 : UInt64) == 10) = true by decide), if_neg (show ¬ ((4 : UInt64) == 3) = true by decide), if_pos (show ((4 : UInt64) == 4) = true by decide)]
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat}
/-- what lies in the memory after Enter: `w`, the words, and the number of the last block of the disk, `e` -/
def Split (w : List UInt8) (e : Nat) (m : Mem) : Prop := (n8 m (CEL + 8) = w.length) ∧ (∀ (i : Nat), i < w.length → m (OUT + i) = w.getD i 0) ∧ (w.length ≤ 16777216) ∧ (n8 m (CEL + 80) = e)
/-- the line, and the number of the last block, are as in `s` -/
def Rests (s : State) (m : Mem) : Prop := (∀ (i : Nat), i < 200 → m (LIN + i) = s.mem (LIN + i)) ∧ (n8 m (CEL + 80) = n8 s.mem (CEL + 80))
theorem Rests.keep {m m' : Mem} {a l : Nat} (q : Rests s m) (h : ∀ (i : Nat), (i < a ∨ a + l ≤ i) → m' i = m i) (r : a + l ≤ 18874448 ∨ (18874456 ≤ a ∧ a + l ≤ 20058112)) : Rests s m' := by
  have e1 : LIN = 20058112 := rfl
  have e2 : CEL = 18874368 := rfl
  exact ⟨fun i hi => (h _ (by omega)).trans (q.1 i hi), (n8_congr fun j hj => h _ (by omega)).trans q.2⟩
/-- **Enter**: the next round finds the words of the line -/
theorem enter_round (G : Good E Z L D d s) (f : n8 s.mem (CEL + 32) = 3) (k : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) :
    After (m s.next) s (fun t => (n8 t.mem (CEL + 32) = 4) ∧ (Split (Words.m (lineOf s)) (n8 s.mem (CEL + 80)) t.mem)) := by
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => cell G i hi
  have c2 : g s.next 2 = 13 := UInt64.toNat_inj.1 ((c 2 (by decide)).trans k)
  have c12 : (g s.next 12).toNat = n8 s.mem (CEL + 96) := c 12 (by decide)
  have cn : (g s.next 12).toNat ≤ 200 := by omega
  rw [m_3 ((c 4 (by decide)).trans f)]; unfold key; dsimp only
  have b1 : ((13 : UInt64) == 13) = true := by decide
  have b2 : ¬ (g s.next 12 == 0) = true := by rw [beq_iff_eq]; intro h; rw [h] at c12; have : (0 : UInt64).toNat = 0 := rfl; omega
  have b3 : ¬ (200 < g s.next 12) := by rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega
  rw [c2, if_pos b1, if_neg b2, if_neg b3]
  generalize hx : s.next = x at *; generalize hn : g x 12 = n at *
  have h0 : After [] s (fun t => Rests s t.mem) := after_nil ⟨fun _ _ => rfl, rfl⟩
  have h1 : After (ce x 30 10 []) s (fun t => Rests s t.mem) := pk_st (Q := Rests s) (R := Rests s) h0 fun m m' q h _ => q.keep h (by simp only [cEL]; decide)
  have h2 : After (raw x (cEL x + 240) 1 7 (ce x 30 10 [])) s (fun t => Rests s t.mem) := by
    unfold raw; refine print_st (prog_st (k := 1) (Q := Rests s) (R := Rests s) (.inl rfl) (cp_st (Q := Rests s) (R := Rests s) (pk_st (Q := Rests s) (R := Rests s) h1 fun m m' q h _ => q.keep h (by decide)) fun m m' q h _ => q.keep h (by decide)) fun m m' out q _ _ _ _ h => ?_)
    exact ⟨fun i hi => (h _ (by unfold LIN; omega) (by unfold LIN CEL; omega)).trans (q.1 i hi), (n8_congr fun j hj => h _ (by unfold CEL; omega) (by unfold CEL; omega)).trans q.2⟩
  have nm : n.toNat % 4294967296 = n.toNat := by omega
  have h3 := cp_st (x := x) (a := lIN x) (b := 0) (n := n) (Q := Rests s) (R := fun m => (slice m 0 n.toNat = lineOf s) ∧ (n8 m (CEL + 80) = n8 s.mem (CEL + 80))) h2 fun m m' q h g => by
    rw [nm] at h g; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.zero_add] at h g
    refine ⟨?_, (n8_congr fun j hj => h _ (by unfold CEL; omega)).trans q.2⟩
    unfold lineOf; rw [← c12]; unfold slice; refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi; rw [Nat.zero_add, g i hi]; exact q.1 i (by omega)
  have h4 := prog_st (x := x) (k := 2) (n := n) (Q := fun m => (slice m 0 n.toNat = lineOf s) ∧ (n8 m (CEL + 80) = n8 s.mem (CEL + 80))) (R := Split (Words.m (lineOf s)) (n8 s.mem (CEL + 80))) (.inr rfl) h3 fun m m' out q w l1 h1 h2 h => by
    have w := w rfl; rw [nm, q.1] at w; subst w
    exact ⟨h2, h1, l1, (n8_congr fun j hj => h _ (by unfold CEL; omega) (by omega)).trans q.2⟩
  refine after_mono (nxt_st (f := 4) (a := 0) (n := 0) (Q := Split (Words.m (lineOf s)) (n8 s.mem (CEL + 80))) (by decide) (.inl rfl) h4) fun t h => ?_
  obtain ⟨m, q, v, k, _⟩ := h; have e2 : CEL = 18874368 := rfl
  exact ⟨v, (n8_congr fun j hj => k _ (by simp; omega) (by omega)).trans q.1, fun i hi => (k _ (by unfold OUT; simp; omega) (by have := q.2.2.1; unfold OUT; omega)).trans (q.2.1 i hi), q.2.2.1, (n8_congr fun j hj => k _ (by simp; omega) (by omega)).trans q.2.2.2⟩
/-- **the round behind it**: `sys` asks for block 0 of our disk, and the next round sees the words, from 512 on, and this block, from 768 on -/
theorem line_round {w : List UInt8} {e : Nat} (G : Good E Z L D d s) (f : n8 s.mem (CEL + 32) = 4) (h : Split w e s.mem) (w0 : 0 < w.length) (w2 : w.length ≤ 256) :
    After (m s.next) s (fun t => (n8 t.mem (CEL + 32) = 6) ∧ (n8 t.mem (CEL + 80) = e) ∧ (t.next.length = 2064) ∧ (∀ (i : Nat), i < 256 → look t.next (512 + i) = w.getD i 0) ∧ (∀ (i : Nat), i < 512 → look t.next (768 + i) = (s.disk (d % 4294967296) 0).getD i 0) ∧ (∀ (i : Nat), i < 256 → t.mem (0x131FF00 + i) = w.getD i 0) ∧ (n8 t.mem (CEL + 104) = w.length - 1)) := by
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => cell G i hi
  have c1 : (g s.next 1).toNat = w.length := (c 1 (by decide)).trans h.1
  have c9 : (g s.next 9).toNat = d := (c 9 (by decide)).trans G.inv.ours
  rw [m_4 ((c 4 (by decide)).trans f)]; unfold line
  have b1 : ¬ (g s.next 1 == 0 || 256 < g s.next 1) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, c1, UInt64.reduceToNat]
    rintro (h | h)
    · rw [h] at c1; have : (0 : UInt64).toNat = 0 := rfl; omega
    · omega
  rw [if_neg b1]; generalize s.next = x at *; generalize g x 1 = n at *
  have e2 : CEL = 18874368 := rfl
  have e3 : OUT = 2097152 := rfl
  have e4 : BLK = 20054016 := rfl
  have nm : n.toNat % 4294967296 = w.length := by omega
  have h0 : After [] s (fun t => (Split w e) t.mem) := after_nil h
  have h1 := zer_st (x := x) (a := wRD x) (n := 256) (Q := Split w e) (R := fun m => (Split w e m) ∧ (∀ (i : Nat), i < 256 → m (20053760 + i) = 0)) h0 (by decide) fun m m' q h g => by
    simp only [wRD, UInt64.reduceToNat, Nat.reduceMod] at h g; exact ⟨⟨(n8_congr fun j hj => h _ (by omega)).trans q.1, fun i hi => (h _ (by omega)).trans (q.2.1 i hi), q.2.2.1, (n8_congr fun j hj => h _ (by omega)).trans q.2.2.2⟩, g⟩
  have h2 := zer_st (x := x) (a := nEW x) (n := 272) (Q := fun m => (Split w e m) ∧ (∀ (i : Nat), i < 256 → m (20053760 + i) = 0)) (R := fun m => (Split w e m) ∧ (∀ (i : Nat), i < 256 → m (20053760 + i) = 0)) h1 (by decide) fun m m' ⟨q, z⟩ h _ => by
    simp only [nEW, UInt64.reduceToNat, Nat.reduceMod] at h; have l := q.2.2.1; exact ⟨⟨(n8_congr fun j hj => h _ (by omega)).trans q.1, fun i hi => (h _ (by omega)).trans (q.2.1 i hi), l, (n8_congr fun j hj => h _ (by omega)).trans q.2.2.2⟩, fun i hi => (h _ (by omega)).trans (z i hi)⟩
  let W : Mem → Prop := fun m => (∀ (i : Nat), i < 256 → m (20053760 + i) = w.getD i 0) ∧ (n8 m (CEL + 80) = e)
  let W' : Mem → Prop := fun m => (W m) ∧ (n8 m (CEL + 104) = w.length - 1)
  have h3 := cp_st (x := x) (a := oUT x) (b := wRD x) (n := n) (Q := fun m => (Split w e m) ∧ (∀ (i : Nat), i < 256 → m (20053760 + i) = 0)) (R := W) h2 fun m m' ⟨q, z⟩ h g => by
    rw [nm] at h g; simp only [wRD, oUT, UInt64.reduceToNat, Nat.reduceMod] at h g
    refine ⟨fun i hi => ?_, (n8_congr fun j hj => h _ (by omega)).trans q.2.2.2⟩
    rcases Nat.lt_or_ge i w.length with lt | ge
    · rw [g i lt]; exact q.2.1 i lt
    · rw [h _ (by omega), z i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none ge]; rfl
  have h4 := pk_st (x := x) (a := cEL x + 8 * 13) (v := n - 1) (Q := W) (R := W') h3 fun m m' q h v => by
    have ea : (cEL x + 8 * 13).toNat % 4294967296 = 18874472 := by simp only [cEL]; decide
    rw [ea] at h v; exact ⟨⟨fun i hi => (h _ (by omega)).trans (q.1 i hi), (n8_congr fun j hj => h _ (by omega)).trans q.2⟩, v.trans (by rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega)⟩
  have hd : After (ce x 13 (n - 1) (cp x (oUT x) (wRD x) n (zer x (nEW x) 272 (zer x (wRD x) 256 [])))) s (fun t => t.disk = s.disk) :=
    disk_st (disk_st (disk_st (disk_st (after_nil rfl) (by decide)) (by decide)) (by decide)) (by decide)
  have keep : ∀ (a l : Nat) (m m' : Mem), 20054016 ≤ a → a + l ≤ 20056064 → W' m → (∀ (i : Nat), (i < a ∨ a + l ≤ i) → m' i = m i) → W' m' := fun a l m m' lo hi q h =>
    ⟨⟨fun i hi => (h _ (by omega)).trans (q.1.1 i hi), (n8_congr fun j hj => h _ (by omega)).trans q.1.2⟩, (n8_congr fun j hj => h _ (by omega)).trans q.2⟩
  have k1 := load_st (x := x) (b := 1) (Q := W') (R := W') (fun t ht => ⟨h4 t ht, hd t ht⟩) fun m m' q h _ => by rw [e4] at h; exact keep _ _ m m' (by decide) (by decide) q h
  have k2 := cp_st (x := x) (a := bLK x) (b := bLK x + 512) (n := 512) (Q := W') (R := W') k1 fun m m' q h _ => by simp only [bLK] at h; exact keep 20054528 512 m m' (by decide) (by decide) q h
  have k3 := cp_st (x := x) (a := lIM x) (b := bLK x + 1024) (n := 272) (Q := W') (R := W') k2 fun m m' q h _ => by simp only [bLK] at h; exact keep 20055040 272 m m' (by decide) (by decide) q h
  have hd : After (cp x (lIM x) (bLK x + 1024) 272 (cp x (bLK x) (bLK x + 512) 512 (load x 1 (ce x 13 (n - 1) (cp x (oUT x) (wRD x) n (zer x (nEW x) 272 (zer x (wRD x) 256 []))))))) s (fun t => t.disk = s.disk) :=
    disk_st (disk_st (disk_st hd (by decide)) (by decide)) (by decide)
  have h5 := load_st (x := x) (b := 0) (Q := W') (R := fun m => (W' m) ∧ (∀ (i : Nat), i < 512 → m (20054016 + i) = (s.disk (d % 4294967296) 0).getD i 0)) (fun t ht => ⟨k3 t ht, hd t ht⟩) fun m m' q h g => by
    rw [c9, e4] at g; rw [e4] at h; exact ⟨⟨⟨fun i hi => (h _ (by omega)).trans (q.1.1 i hi), (n8_congr fun j hj => h _ (by omega)).trans q.1.2⟩, (n8_congr fun j hj => h _ (by omega)).trans q.2⟩, g⟩
  refine after_mono (nxt_st (f := 6) (a := wRD x) (n := 1552) (Q := fun m => (W' m) ∧ (∀ (i : Nat), i < 512 → m (20054016 + i) = (s.disk (d % 4294967296) 0).getD i 0)) (by decide) (.inr (by simp only [wRD]; decide)) h5) fun t h => ?_
  obtain ⟨m, ⟨⟨q, q13⟩, b⟩, v, k, nx, g⟩ := h; simp only [wRD, UInt64.reduceToNat, Nat.reduceAdd] at v k nx g
  have lk : ∀ (i : Nat), i < 2064 → look t.next i = t.mem i := fun i hi => by rw [nx]; exact slice_look _ _ _ hi
  refine ⟨v, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q.2, by rw [nx]; simp [slice], fun i hi => ?_, fun i hi => ?_, fun i hi => (k _ (by omega) (by omega)).trans (q.1 i hi), (n8_congr fun j hj => k _ (by omega) (by omega)).trans q13⟩
  · rw [lk _ (by omega), g i (by omega)]; exact q.1 i hi
  · rw [lk _ (by omega), show 768 + i = 512 + (256 + i) by omega, g (256 + i) (by omega), show 20053760 + (256 + i) = 20054016 + i by omega]; exact b i hi
end
/-! ## Three rounds -/
theorem blocks_same {l l' : Layout} (h : ∀ (k : Nat), 1 ≤ k → k ≤ 4 → l.part k = l'.part k) (e : l.last = l'.last) (w : List UInt8) : Sandbox.blocks l w = Sandbox.blocks l' w := by
  unfold Sandbox.blocks; split
  · cases Sandbox.number w with
    | none => rfl
    | some n =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases q : (1 ≤ n) ∧ (n ≤ 4)
      · rw [h n q.1 q.2, e]
      · rw [if_neg (fun g => q ⟨g.2.1, g.2.2.1⟩), if_neg (fun g => q ⟨g.2.1, g.2.2.1⟩)]
  · rw [e]
theorem rights_same {l l' : Layout} (h : ∀ (k : Nat), 1 ≤ k → k ≤ 4 → l.part k = l'.part k) (e : l.last = l'.last) : ∀ (ws : List (List UInt8)) (k : Rights), Sandbox.rights l ws k = Sandbox.rights l' ws k := by
  intro ws; induction ws with
  | nil => intro k; rfl
  | cons w ws ih => intro k; simp only [Sandbox.rights, blocks_same h e, ih]
/-- the table in the input is the one of block 0 -/
theorem lay_table {x : List UInt8} {b : List UInt8} (h : ∀ (i : Nat), i < 512 → look x (768 + i) = b.getD i 0) (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) : (layIn x).part k = Sandbox.table b k := by
  have r : ∀ (q : UInt64) (i : Nat), q.toNat = 768 + i → i < 512 → (rd x q).toNat = (b.getD i 0).toNat := fun q i e hi => by rw [← h i hi, ← e]; unfold rd look; rw [UInt8.toNat_toUInt64]
  have l : ∀ (q : UInt64) (i : Nat), q.toNat = 768 + i → i + 3 < 512 → (l4 x q).toNat = (b.getD i 0).toNat + 256 * (b.getD (i + 1) 0).toNat + 65536 * (b.getD (i + 2) 0).toNat + 16777216 * (b.getD (i + 3) 0).toNat := fun q i e hi => by
    have a : ∀ (j : Nat), j < 4 → (q + UInt64.ofNat j).toNat = 768 + (i + j) := fun j hj => by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    have r0 := r q i e (by omega); have r1 := r (q + 1) (i + 1) (a 1 (by decide)) (by omega); have r2 := r (q + 2) (i + 2) (a 2 (by decide)) (by omega); have r3 := r (q + 3) (i + 3) (a 3 (by decide)) (by omega)
    have := (b.getD i 0).toNat_lt; have := (b.getD (i + 1) 0).toNat_lt; have := (b.getD (i + 2) 0).toNat_lt; have := (b.getD (i + 3) 0).toNat_lt
    unfold l4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, r0, r1, r2, r3]; omega
  have p : (pt x (UInt64.ofNat k)).toNat = 768 + (446 + 16 * (k - 1)) := by
    have c : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases c with rfl | rfl | rfl | rfl <;> simp only [pt] <;> decide
  have kd : (rd x (pt x (UInt64.ofNat k) + 4) = 0) ↔ (b.getD (446 + 16 * (k - 1) + 4) 0 = 0) := by
    rw [← UInt64.toNat_inj, r _ (446 + 16 * (k - 1) + 4) (by rw [UInt64.toNat_add, p]; simp only [UInt64.reduceToNat]; omega) (by omega), ← UInt8.toNat_inj]; rfl
  unfold layIn Sandbox.table; dsimp only; rw [ite_congr (propext kd) (fun _ => rfl) (fun _ => rfl)]
  rw [l (pt x (UInt64.ofNat k) + 8) (446 + 16 * (k - 1) + 8) (by rw [UInt64.toNat_add, p]; simp only [UInt64.reduceToNat]; omega) (by omega), l (pt x (UInt64.ofNat k) + 12) (446 + 16 * (k - 1) + 12) (by rw [UInt64.toNat_add, p]; simp only [UInt64.reduceToNat]; omega) (by omega)]
theorem bad_phase {x o : List UInt8} {s : State} (k : UInt64) : After (bad x k o) s (fun t => phase t = 3) := by
  unfold bad prompt; exact after_mono (nxt_st (Q := fun _ => True) (by decide) (.inl rfl) (yes _ s)) fun t ⟨_, _, v, _⟩ => v
/-- when a key is waited for, a disk is ours, and the start is over -/
theorem started {b s : State} (B : Start b) (r : Rounds b s) (f : ¬ starting (n8 s.mem (CEL + 32))) : ∃ (d : Nat) (L : Rights), Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d s := by
  cases always r B with
  | begins G e => exact absurd (by rw [e]; unfold starting; decide) f
  | first d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | tables d i _ G e => exact absurd (by rw [e]; unfold starting; decide) f
  | gates d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | search d G e => exact absurd (by rcases e with e | e <;> rw [e] <;> unfold starting <;> decide) f
  | mark d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | limits d G e => exact absurd (by rw [e]; unfold starting; decide) f
  | runs d L G => exact ⟨d, L, G⟩
/-- our disk, as `sys` knows it: its partitions, from its block 0, and its last block -/
def layoutOf (s : State) : Layout := ⟨Sandbox.table (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0), n8 s.mem (CEL + 80)⟩
/-- **two rounds after Enter** the words of the line and block 0 of the disk are there to be read -/
theorem line_there {b s t u : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (r1 : Round s t) (r2 : Round t u) :
    ∃ (d : Nat) (L : Rights) (q : List UInt8), (Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d s) ∧ (Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d u) ∧
      ((g u.next 4).toNat = 6) ∧ ((g u.next 10).toNat = n8 s.mem (CEL + 80)) ∧ (Here u.next 512 (joined (Sandbox.words (lineOf s) []) ++ 0 :: q)) ∧ (∀ w ∈ Sandbox.words (lineOf s) [], Plain w) ∧ (Sandbox.meaning (layIn u.next) (Sandbox.words (lineOf s) []) = Sandbox.line (layoutOf s) (lineOf s)) ∧
      ((joined (Sandbox.words (lineOf s) [])).length ≤ 201) ∧ (∀ (i : Nat), i < 256 → look u.next (512 + i) = u.mem (0x131FF00 + i)) ∧ (n8 u.mem (CEL + 104) = (joined (Sandbox.words (lineOf s) [])).length) ∧ (∀ (i : Nat), i < 512 → look u.next (768 + i) = (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0).getD i 0) ∧ (∀ (e q : Nat), u.disk e q = s.disk e q) := by
  have f' : n8 s.mem (CEL + 32) = 3 := f
  obtain ⟨d, L, G⟩ := started B r (by rw [f']; unfold starting; decide)
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
  have Gt := run_stage hE G t r1; have Gu := run_stage hE Gt u r2; have pt : phase t = 4 := (enter_round G f' key n0 n2 t r1).1; have du : ∀ (e q : Nat), u.disk e q = t.disk e q := part_quiet Gt (by unfold phase at pt; omega) (round_part r2 (m_length _))
  have dt : ∀ (e q : Nat), t.disk e q = s.disk e q := part_quiet G (by omega) (round_part r1 (m_length _))
  have ll : (lineOf s).length = n8 s.mem (CEL + 96) := by simp [lineOf, slice]
  obtain ⟨p4, sp⟩ := enter_round G f' key n0 n2 t r1
  have wo := words_ok (lineOf s) (by omega); obtain ⟨pl, wl⟩ := words_plain (lineOf s) [] z (by simp) (by simp; omega)
  have w1 : (Words.m (lineOf s)).length = (joined (Sandbox.words (lineOf s) [])).length + 1 := by rw [wo]; simp
  simp only [List.length_nil, Nat.zero_add] at wl
  obtain ⟨p6, c10, xl, h1, h2, h3, h13⟩ := line_round Gt p4 sp (by omega) (by omega) u r2
  have here : Here u.next 512 (joined (Sandbox.words (lineOf s) []) ++ 0 :: (u.next.drop 512).drop (Words.m (lineOf s)).length) := by
    refine ⟨?_, by simp; omega, by omega⟩
    have a : joined (Sandbox.words (lineOf s) []) ++ 0 :: (u.next.drop 512).drop (Words.m (lineOf s)).length = Words.m (lineOf s) ++ (u.next.drop 512).drop (Words.m (lineOf s)).length := by rw [wo]; simp
    rw [a]; show u.next.drop 512 = _
    have tk : (u.next.drop 512).take (Words.m (lineOf s)).length = Words.m (lineOf s) := by
      apply List.ext_getElem (by simp; omega); intro i i1 i2
      have q := h1 i (by omega); unfold look at q
      rw [List.getElem_take, List.getElem_drop]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem i2] at q; exact q
    exact ((List.take_append_drop _ _).symm).trans (by rw [tk])
  have g10 : (g u.next 10).toNat = n8 s.mem (CEL + 80) := (cell Gu 10 (by decide)).trans c10
  have same : Sandbox.meaning (layIn u.next) (Sandbox.words (lineOf s) []) = Sandbox.line (layoutOf s) (lineOf s) := by
    unfold Sandbox.line Sandbox.meaning Sandbox.allRights; rw [rights_same (l := layIn u.next) (l' := layoutOf s) (fun k k1 k4 => ?_) g10, rights_same (l := layIn u.next) (l' := layoutOf s) (fun k k1 k4 => ?_) g10]
    all_goals (unfold layoutOf; rw [G.inv.ours]; exact lay_table (fun i hi => by rw [h2 i hi, dt]) k k1 k4)
  exact ⟨d, L, _, G, Gu, (cell Gu 4 (by decide)).trans p6, g10, here, pl, same, by omega, fun i hi => by rw [h1 i hi, h3 i hi], by rw [h13, w1]; rfl, fun i hi => by rw [h2 i hi, dt, G.inv.ours], fun e q => (du e q).trans (dt e q)⟩
/-- **What is typed is what is given.** `s`: `sys` waits for a key (state 3), and the key is Enter (13); `lineOf s`: the letters up to now, 1 to 200, none of them 0. Three rounds later: if the line means (spec/Typing.lean) that a program runs with the rights `k`, then `sys` is in state 17, where `machine_typed` begins, and the typed rights are `k`. In all other cases the prompt is back. -/
theorem typed_line {b s t u v : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (big : n8 s.mem (CEL + 80) + 1 < 18446744073709551616)
    (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) :
    match Sandbox.line (layoutOf s) (lineOf s) with
    | .runs k _ _ => (phase v = 17) ∧ (typed v.next = flat k)
    | _ => phase v = 3 := by
  obtain ⟨d, L, q, _, _, f6, g10, here, pl, same, _⟩ := line_there B r f key n0 n2 z r1 r2
  have R := line_means (x := u.next) (s := u) (by rw [g10]; exact big) (m_6 f6 r3) here pl
  rw [same] at R; cases e : Sandbox.line (layoutOf s) (lineOf s) with
  | badRight => rw [e] at R; obtain ⟨o, R⟩ := R; unfold Round at r3; rw [R] at r3; exact bad_phase 3 v r3
  | badName => rw [e] at R; obtain ⟨o, R⟩ := R; unfold Round at r3; rw [R] at r3; exact bad_phase 6 v r3
  | runs k _ _ => rw [e] at R; exact R v r3
end
end Sys
