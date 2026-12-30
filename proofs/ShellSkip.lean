-- SPDX-License-Identifier: GPL-2.0-only
import ShellOpen
/-! # nano/next/shell.lean: `skip`, behind the end that belongs to a beginning; numbers of four bytes; the number of tools -/
namespace Script
open Shell (Word Piece State World Cmd Simple End)
open Parse (Ok OkW FineC FineS)
/-- the signs that `skip` looks at -/
def turn (b : UInt8) : Bool := b = 20 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 30
theorem skip_step {n : Nat} {x i d w} {b : UInt8} (h : rd x i = b.toUInt64) (hb : turn b = false) : skip (n + 1) x i d w = skip n x (i + 1) d w := by
  have a : ∀ b : UInt8, turn b = false → (b.toUInt64 == 27 || b.toUInt64 == 20) = false ∧ (b.toUInt64 == 28) = false ∧ (b.toUInt64 == 24 || b.toUInt64 == 25 || b.toUInt64 == 26 || b.toUInt64 == 30) = false := allBytes (by decide +kernel)
  obtain ⟨a1, a2, a3⟩ := a b hb
  rw [skip, h]; simp only [a1, a2, a3, Bool.false_and, Bool.false_eq_true, if_false]
theorem skip_flat {x : List UInt8} {e d w : UInt64} (l : List UInt8) (hl : ∀ b ∈ l, turn b = false) : ∀ (n : Nat) (i : UInt64) (r : List UInt8), Seg x i e (l ++ r) → l.length ≤ n → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - l.length) x j d w := by
  induction l with
  | nil => intro n i r h _; exact ⟨i, h, rfl⟩
  | cons b l ih =>
    intro n i r h hn; obtain ⟨n, rfl⟩ := fuel' hn (by simp); obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    obtain ⟨j, g1, g2⟩ := ih (fun b hb => hl b (by simp [hb])) n (i + 1) r h3 (by simpa using hn)
    exact ⟨j, g1, by rw [skip_step h2 (hl b (by simp)), g2]; simp⟩
theorem skip_up {n : Nat} {x i d w} {b : UInt8} (h : rd x i = b.toUInt64) (hb : b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 30) : skip (n + 1) x i d w = skip n x (i + 1) (d + 1) w := by
  rw [skip, h]; rcases hb with rfl | rfl | rfl | rfl <;> rfl
theorem skip_down {n : Nat} {x i d w} {b : UInt8} (h : rd x i = b.toUInt64) (hb : b = 27 ∨ b = 20) (hd : d.toNat + 1 < 2 ^ 64) : skip (n + 1) x i (d + 1) w = skip n x (i + 1) d w := by
  have : (d + 1 == 0) = false := by rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_add]; simp; omega
  rw [skip, h]; rcases hb with rfl | rfl <;> simp [this]
theorem skip_else {n : Nat} {x i d w} (h : rd x i = 28) (hd : d.toNat + 1 < 2 ^ 64) : skip (n + 1) x i (d + 1) w = skip n x (i + 1) (d + 1) w := by
  have : (d + 1 == 0) = false := by rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_add]; simp; omega
  rw [skip, h]; simp [this]
theorem turn_big {b : UInt8} (h : big b) : turn b = false := by
  have a : ∀ b : UInt8, (32 ≤ b ∨ b = 10) → turn b = false := allBytes (by decide +kernel)
  exact a b h
theorem word_flat {w : Word} (h : OkW w) : ∀ b ∈ Shell.wordCode w, turn b = false := fun b hb => by
  have n : ∀ c : UInt8, turn c = true → c ∉ Shell.wordCode w := fun c hc => Parse.word_not h c (by
    have a : ∀ c : UInt8, turn c = true → ¬ 32 ≤ c := allBytes (by decide +kernel)
    exact a c hc) (by
    have a : ∀ c : UInt8, turn c = true → c ≠ 10 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ c ≠ 5 := allBytes (by decide +kernel)
    exact a c hc) (by
    have a : ∀ c : UInt8, turn c = true → c ≠ 12 ∧ c ≠ 15 := allBytes (by decide +kernel)
    exact a c hc)
  cases q : turn b with | false => rfl | true => exact absurd hb (n b q)
theorem flat_flat {w : Word} (h : OkW w) : ∀ b ∈ Shell.flatCode w, turn b = false := fun b hb => by
  have n : ∀ c : UInt8, turn c = true → c ∉ Shell.flatCode w := fun c hc => Parse.flat_not h c (by
    have a : ∀ c : UInt8, turn c = true → ¬ 32 ≤ c := allBytes (by decide +kernel)
    exact a c hc) (by
    have a : ∀ c : UInt8, turn c = true → c ≠ 10 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ c ≠ 5 := allBytes (by decide +kernel)
    exact a c hc) (by
    have a : ∀ c : UInt8, turn c = true → c ≠ 12 ∧ c ≠ 15 := allBytes (by decide +kernel)
    exact a c hc)
  cases q : turn b with | false => rfl | true => exact absurd hb (n b q)
theorem name_flat {y : Text} (h : Shell.isName y = true) : ∀ b ∈ y, turn b = false := fun b hb => turn_big (name_big h b hb)
theorem simple_flat {c : Simple} (h : FineS c) : ∀ b ∈ c.code, turn b = false := by
  intro b hb; simp only [Simple.code, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap] at hb
  rcases hb with rfl | ⟨w, hw, hb⟩ | hb
  · rfl
  · exact word_flat (h.1 w hw) b hb
  · cases hf : c.file with
    | none => rw [hf] at hb; simp at hb
    | some f => rw [hf] at hb; rcases List.mem_cons.1 hb with rfl | hb; rfl; exact word_flat (h.2.2 f hf).1 b hb
/-- a whole command is passed: what begins in it ends in it -/
theorem skip_cmd {x : List UInt8} {e w : UInt64} (c : Cmd) : FineC c → ∀ (n : Nat) (i d : UInt64) (r : List UInt8), Seg x i e (c.code ++ r) → c.code.length ≤ n → d.toNat + c.code.length < 2 ^ 40 →
    ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - c.code.length) x j d w := by
  -- a beginning, what is inside, an end
  have wrap : ∀ (b z : UInt8) (l : List UInt8), (b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 30) → (z = 27 ∨ z = 20) → ∀ (n : Nat) (i d : UInt64) (r : List UInt8),
      (∀ (n : Nat) (i d : UInt64) (r : List UInt8), Seg x i e (l ++ r) → l.length ≤ n → d.toNat + l.length < 2 ^ 40 → 0 < d.toNat → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - l.length) x j d w) →
      Seg x i e (b :: (l ++ [z]) ++ r) → (b :: (l ++ [z])).length ≤ n → d.toNat + (b :: (l ++ [z])).length < 2 ^ 40 → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - (b :: (l ++ [z])).length) x j d w := by
    intro b z l hb hz n i d r inner h hn hd
    simp only [List.length_cons, List.length_append, List.length_nil] at hn hd ⊢
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨-, h2, h3, -⟩ := Seg.cons (b := b) (l := l ++ z :: r) (h.of_eq (by simp))
    have d1 : (d + 1).toNat = d.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    obtain ⟨j, g1, g2⟩ := inner n (i + 1) (d + 1) (z :: r) h3 (by omega) (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - l.length = m + 1 := ⟨n - l.length - 1, by omega⟩
    obtain ⟨-, k2, k3, -⟩ := Seg.cons g1
    exact ⟨j + 1, k3, by rw [skip_up h2 hb, g2, hm, skip_down k2 hz (by omega)]; congr 1; omega⟩
  -- two pieces
  have two : ∀ (l m : List UInt8), (∀ (n : Nat) (i d : UInt64) (r : List UInt8), Seg x i e (l ++ r) → l.length ≤ n → d.toNat + l.length < 2 ^ 40 → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - l.length) x j d w) →
      (∀ (n : Nat) (i d : UInt64) (r : List UInt8), Seg x i e (m ++ r) → m.length ≤ n → d.toNat + m.length < 2 ^ 40 → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - m.length) x j d w) →
      ∀ (n : Nat) (i d : UInt64) (r : List UInt8), Seg x i e (l ++ m ++ r) → (l ++ m).length ≤ n → d.toNat + (l ++ m).length < 2 ^ 40 → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - (l ++ m).length) x j d w := by
    intro l m a b n i d r h hn hd; rw [List.length_append] at hn hd ⊢
    obtain ⟨j, g1, g2⟩ := a n i d (m ++ r) (h.of_eq (by simp)) (by omega) (by omega)
    obtain ⟨k, q1, q2⟩ := b (n - l.length) j d r g1 (by omega) (by omega)
    exact ⟨k, q1, by rw [g2, q2]; congr 1; omega⟩
  have flat : ∀ l : List UInt8, (∀ b ∈ l, turn b = false) → ∀ (n : Nat) (i d : UInt64) (r : List UInt8), Seg x i e (l ++ r) → l.length ≤ n → d.toNat + l.length < 2 ^ 40 → ∃ j, Seg x j e r ∧ skip n x i d w = skip (n - l.length) x j d w :=
    fun l hl n i d r h hn _ => skip_flat l hl n i r h hn
  induction c with
  | pipe l =>
    intro ok; refine flat _ fun b hb => ?_
    simp only [Cmd.code, List.mem_append, List.mem_flatMap, List.mem_singleton] at hb
    rcases hb with ⟨c, hc, hb⟩ | rfl; exact simple_flat (ok.2 c hc) b hb; rfl
  | set y v =>
    intro ok; refine flat _ fun b hb => ?_
    simp only [Cmd.code, List.cons_append, List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | rfl | hb; rfl; exact name_flat ok.1 b hb; rfl; exact flat_flat ok.2 b hb
  | nothing => intro _; exact flat _ (by decide)
  | blank => intro _; exact flat _ (by simp [Cmd.code])
  | then' a b iha ihb => intro ok; exact two _ _ (iha ok.1) (ihb ok.2)
  | and a b iha ihb =>
    intro ok n i d r h hn hd
    have z : (Cmd.and a b).code = a.code ++ 24 :: (b.code ++ [27]) := by simp [Cmd.code]
    rw [z] at h hn hd ⊢
    exact two _ _ (iha ok.1) (fun n i d r h hn hd => wrap 24 27 _ (by simp) (by simp) n i d r (fun n i d r h hn hd _ => ihb ok.2 n i d r h hn hd) h hn hd) n i d r h hn hd
  | or a b iha ihb =>
    intro ok n i d r h hn hd
    have z : (Cmd.or a b).code = a.code ++ 25 :: (b.code ++ [27]) := by simp [Cmd.code]
    rw [z] at h hn hd ⊢
    exact two _ _ (iha ok.1) (fun n i d r h hn hd => wrap 25 27 _ (by simp) (by simp) n i d r (fun n i d r h hn hd _ => ihb ok.2 n i d r h hn hd) h hn hd) n i d r h hn hd
  | cond c a b ihc iha ihb =>
    intro ok n i d r h hn hd
    have z : (Cmd.cond c a b).code = c.code ++ 26 :: ((a.code ++ 28 :: b.code) ++ [27]) := by simp [Cmd.code]
    rw [z] at h hn hd ⊢
    refine two _ _ (ihc ok.1) (fun n i d r h hn hd => wrap 26 27 _ (by simp) (by simp) n i d r (fun n i d r h hn hd h0 => ?_) h hn hd) n i d r h hn hd
    simp only [List.length_append, List.length_cons] at hn hd ⊢
    obtain ⟨j, g1, g2⟩ := iha ok.2.1 n i d (28 :: (b.code ++ r)) (h.of_eq (by simp)) (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - a.code.length = m + 1 := ⟨n - a.code.length - 1, by omega⟩
    obtain ⟨-, k2, k3, -⟩ := Seg.cons g1
    obtain ⟨k, q1, q2⟩ := ihb ok.2.2 m (j + 1) d r k3 (by omega) (by omega)
    have dd : d = (d - 1) + 1 := by simp
    have d1 : (d - 1).toNat = d.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
    exact ⟨k, q1, by rw [g2, hm, dd, skip_else k2 (by omega), ← dd, q2]; congr 1; omega⟩
  | each y l a iha =>
    intro ok n i d r h hn hd
    have z : (Cmd.each y l a).code = 30 :: ((y ++ 4 :: (l.flatMap Shell.wordCode ++ [31]) ++ a.code) ++ [20]) := by simp [Cmd.code]
    rw [z] at h hn hd ⊢
    refine wrap 30 20 _ (by simp) (by simp) n i d r (fun n i d r h hn hd _ => two _ _ (flat _ fun b hb => ?_) (iha ok.2.2) n i d r h hn hd) h hn hd
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hb
    rcases hb with hb | rfl | ⟨w, hw, hb⟩ | rfl; exact name_flat ok.1 b hb; rfl; exact word_flat (ok.2.1 w hw) b hb; rfl
/-- behind a command and its end, or its `else` -/
theorem skip_end {x : List UInt8} {e : UInt64} {c : Cmd} (ok : FineC c) {z : UInt8} (hz : z = 27 ∨ z = 20) {i : UInt64} {r : List UInt8} (h : Seg x i e (c.code ++ z :: r)) : ∀ w, Seg x (skip (len' x) x i 0 w) e r := by
  intro w
  have f := h.fuel; have l := h.le; simp only [List.length_append, List.length_cons] at f l
  obtain ⟨j, g1, g2⟩ := skip_cmd (w := w) c ok (len' x) i 0 _ h (by omega) (by simp; omega)
  obtain ⟨m, hm⟩ : ∃ m, len' x - c.code.length = m + 1 := ⟨len' x - c.code.length - 1, by omega⟩
  obtain ⟨-, k2, k3, -⟩ := Seg.cons g1
  rw [g2, hm, skip, k2, if_pos (by rcases hz with rfl | rfl <;> rfl), if_pos (by rfl)]; exact k3
theorem skip_then {x : List UInt8} {e : UInt64} {c : Cmd} (ok : FineC c) {i : UInt64} {r : List UInt8} (h : Seg x i e (c.code ++ 28 :: r)) : Seg x (skip (len' x) x i 0 1) e r := by
  have f := h.fuel; have l := h.le; simp only [List.length_append, List.length_cons] at f l
  obtain ⟨j, g1, g2⟩ := skip_cmd (w := 1) c ok (len' x) i 0 _ h (by omega) (by simp; omega)
  obtain ⟨m, hm⟩ : ∃ m, len' x - c.code.length = m + 1 := ⟨len' x - c.code.length - 1, by omega⟩
  obtain ⟨-, k2, k3, -⟩ := Seg.cons g1
  rw [g2, hm, skip, k2, if_neg (by decide), if_pos (by decide)]; exact k3
/-! ## Numbers of four bytes -/
theorem w4_eq (a : UInt64) (o : Text) : Brain.w4 a o = o ++ le4 a.toNat := by
  have q : ∀ (a : UInt64) (m : Nat), a.toNat % 256 = m % 256 → a.toUInt8 = m.toUInt8 := fun a m h => UInt8.toNat_inj.1 (by simpa using h)
  simp only [Brain.w4, put_eq, List.append_assoc, List.cons_append, List.nil_append, le4]
  rw [q a a.toNat rfl, q (a >>> 8) (a.toNat / 256) (by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]), q (a >>> 16) (a.toNat / 65536) (by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]),
    q (a >>> 24) (a.toNat / 16777216) (by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow])]
theorem b4_eq {b : List UInt8} {i e : UInt64} {n : Nat} {r : List UInt8} (h : Seg b i e (le4 n ++ r)) (hn : n < 2 ^ 32) : (b4 b i).toNat = n ∧ Seg b (i + 4) e r := by
  obtain ⟨-, a1, h1, -⟩ := Seg.cons h; obtain ⟨-, a2, h2, -⟩ := Seg.cons h1; obtain ⟨-, a3, h3, -⟩ := Seg.cons h2; obtain ⟨-, a4, h4, -⟩ := Seg.cons h3
  rw [show i + 1 + 1 = i + 2 by rw [UInt64.add_assoc]; rfl] at *; rw [show i + 2 + 1 = i + 3 by rw [UInt64.add_assoc]; rfl] at *
  refine ⟨?_, by rw [show i + 4 = i + 3 + 1 by rw [UInt64.add_assoc]; rfl]; exact h4⟩
  rw [b4, a1, a2, a3, a4]; simp [UInt64.toNat_add, UInt64.toNat_mul]; omega
/-! ## How many tools a pipeline has -/
theorem tools_eq {x : List UInt8} {e : UInt64} (l : List UInt8) (hl : 22 ∉ l) : ∀ (n : Nat) (i k : UInt64) (r : List UInt8), Seg x i e (l ++ 22 :: r) → l.length < n → k.toNat + l.length < 2 ^ 40 → (tools n x i k).toNat = k.toNat + l.count 21 := by
  induction l with
  | nil => intro n i k r h hn _; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨-, h2, -, -⟩ := Seg.cons h; rw [tools, h2]; simp
  | cons b l ih =>
    intro n i k r h hn hk; simp only [List.mem_cons, not_or] at hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn)); obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    simp only [List.length_cons] at hn hk
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [tools, h2, if_neg (by rw [beq_iff_eq, show (22 : UInt64) = (22 : UInt8).toUInt64 from rfl, u8c]; exact Ne.symm hl.1), ih hl.2 n _ _ r h3 (by omega) (by split <;> omega), List.count_cons]
    by_cases q : b = 21
    · subst q; simp [k1]; omega
    · rw [if_neg (by rw [beq_iff_eq, show (21 : UInt64) = (21 : UInt8).toUInt64 from rfl, u8c]; exact q)]; simp [q]
theorem simples_count (l : List Simple) (h : ∀ c ∈ l, FineS c) : 22 ∉ l.flatMap Simple.code ∧ (l.flatMap Simple.code).count 21 = l.length := by
  have w : ∀ (c : UInt8), c = 21 ∨ c = 22 → ∀ w, OkW w → c ∉ Shell.wordCode w := fun c hc w hw => Parse.word_not hw c (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide)
  have s : ∀ (c : UInt8), c = 21 ∨ c = 22 → ∀ a, FineS a → c ∉ a.words.flatMap Shell.wordCode ++ (match a.file with | none => [] | some f => 11 :: Shell.wordCode f) := fun c hc a ha z => by
    rcases List.mem_append.1 z with z | z
    · obtain ⟨u, hu, z⟩ := List.mem_flatMap.1 z; exact w c hc u (ha.1 u hu) z
    · cases hf : a.file with
      | none => rw [hf] at z; cases z
      | some f => rw [hf] at z; rcases List.mem_cons.1 z with rfl | z; (rcases hc with h | h <;> revert h <;> decide); exact w c hc f (ha.2.2 f hf).1 z
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i1, i2⟩ := ih fun c hc => h c (by simp [hc]); have ha := h a (by simp)
    have c1 : a.code = 21 :: (a.words.flatMap Shell.wordCode ++ (match a.file with | none => [] | some f => 11 :: Shell.wordCode f)) := rfl
    rw [List.flatMap_cons, List.mem_append, not_or, List.count_append, i2, c1]
    exact ⟨⟨by rw [List.mem_cons, not_or]; exact ⟨by decide, s 22 (by simp) a ha⟩, i1⟩, by rw [List.count_cons_self, List.count_eq_zero.2 (s 21 (by simp) a ha)]; simp; omega⟩
end Script
