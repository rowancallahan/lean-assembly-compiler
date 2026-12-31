-- SPDX-License-Identifier: GPL-2.0-only
import CallWords
import CallTable
/-! # nano/next/call.lean: the options
`opts` reads them as getopt does: here, that it finds what `options` of the specification says, for any letters. -/
namespace Call
open Script (codeW fuel fuel')
/-- the letters from place `j` of the table on -/
theorem among_eq (l : Text) : ∀ (n : Nat) {t : Text} {j e : UInt64} {r : Text} {c b : UInt8}, Seg t j e (l ++ c :: r) → (c = 47 ∨ c = 10) → (∀ a ∈ l, a ≠ 47 ∧ a ≠ 10) → l.length < n → (among n t j b.toUInt64 == 1) = decide (b ∈ l) := by
  induction l with
  | nil =>
    intro n t j e r c b h hc _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨-, h2, -, -⟩ := Seg.cons h; rw [among, h2]; rcases hc with rfl | rfl <;> simp
  | cons a l ih =>
    intro n t j e r c b h hc hl hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨-, h2, h3, -⟩ := Seg.cons h; have q := hl a (by simp)
    rw [among, h2, if_neg (by simp [eqn, q.1, q.2])]
    by_cases z : a = b
    · subst z; simp
    · rw [if_neg (by simpa [u8c] using z), ih n h3 hc (fun d hd => hl d (by simp [hd])) (by simpa using hn)]; simp [Ne.symm z]
def bitB (c : UInt8) : UInt64 := bit c.toUInt64
def bits (l : List (UInt8 × Text)) (r : UInt64) : UInt64 := l.foldl (fun r o => r ||| bitB o.1) r
/-- what `opts` finds, and what the specification says: where the other words begin, or 0; and the letters -/
def Found (x : List UInt8) (z r : UInt64) (o : Opt) : Option (List (UInt8 × Text) × List Text) → Prop
  | none => o.ops = 0
  | some (l, ws) => Seg x o.ops z (codeW ws) ∧ o.xt = bits l r
theorem Found.add {x z r o c a} : ∀ {s : Option (List (UInt8 × Text) × List Text)}, Found x z (r ||| bitB c) o s → Found x z r o (_root_.add (c, a) s)
  | none, h => h
  | some (_, _), h => h
/-- where the option letters stand in the table: at `j` those without a value, at `w` those with one -/
structure Letters (t : Text) (j w : UInt64) (F W : Text) : Prop where
  f : ∃ e r c, Seg t j e (F ++ c :: r) ∧ (c = 47 ∨ c = 10)
  w : ∃ e r c, Seg t w e (W ++ c :: r) ∧ (c = 47 ∨ c = 10)
  fl : ∀ a ∈ F, a ≠ 47 ∧ a ≠ 10
  wl : ∀ a ∈ W, a ≠ 47 ∧ a ≠ 10
theorem Letters.among {t j w F W} (h : Letters t j w F W) (b : UInt8) : (among (len' t) t j b.toUInt64 == 1) = decide (b ∈ F) ∧ (Call.among (len' t) t w b.toUInt64 == 1) = decide (b ∈ W) := by
  obtain ⟨e, r, c, h1, h2⟩ := h.f; obtain ⟨e', r', c', h3, h4⟩ := h.w
  exact ⟨among_eq F _ h1 h2 h.fl (by have := h1.fuel; simp at this; omega), among_eq W _ h3 h4 h.wl (by have := h3.fuel; simp at this; omega)⟩
theorem codeW_pos (w : Text) (ws : List Text) : codeW (w :: ws) ≠ [] := by rw [codeW_cons]; simp
/-- the rest `cs` of a word with options is at `i` -/
def Inside (t : Text) (j w : UInt64) (F W cs : Text) (as : List Text) : Prop := ∀ (n : Nat) {x : List UInt8} {i z r : UInt64}, Big cs → (∀ a ∈ as, Big a) → Seg x i z (cs ++ 15 :: codeW as) → cs.length + (codeW as).length + 2 ≤ n → Found x z r (opts n x t i z j w 1 r) (options F W cs as)
/-- a word begins at `i` -/
def Begins (t : Text) (j w : UInt64) (F W : Text) (as : List Text) : Prop := ∀ (n : Nat) {x : List UInt8} {i z r : UInt64}, (∀ a ∈ as, Big a) → Seg x i z (codeW as) → (codeW as).length + 1 ≤ n → Found x z r (opts n x t i z j w 0 r) (options F W [] as)
theorem Begins.inside {t j w F W as} (h : Begins t j w F W as) : Inside t j w F W [] as := by
  intro n x i z r _ ha hs hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨-, h2, h3, -⟩ := Seg.cons (show Seg x i z (15 :: codeW as) from hs)
  rw [opts, h2]; exact h n ha h3 (by simp at hn; omega)
theorem opts_eq {t : Text} {j w : UInt64} {F W : Text} (L : Letters t j w F W) (cs : Text) (as : List Text) : Inside t j w F W cs as ∧ (cs = [] → Begins t j w F W as) := by
  have step : ∀ {c cs as n x i z r}, Big (c :: cs) → Seg x i z (c :: cs ++ 15 :: codeW as) → opts (n + 1) x t i z j w 1 r =
      (if c ∈ F then opts n x t (i + 1) z j w 1 (r ||| bitB c) else if c ∈ W then (if (if rd x (i + 1) == 15 then i + 2 else i + 1) < z then opts n x t (past x (if rd x (i + 1) == 15 then i + 2 else i + 1)) z j w 0 (r ||| bitB c) else { ops := 0, xt := r }) else { ops := 0, xt := r }) := fun {c cs as n x i z r} hb hs => by
    obtain ⟨-, h2, -, -⟩ := Seg.cons hs
    rw [opts, h2]; dsimp only; rw [(not15 (hb c (by simp))).1, (L.among c).1, (L.among c).2]; simp only [decide_eq_true_eq]; rfl
  induction cs, as using options.induct F W with
  | case1 c cs as hc ih =>
    refine ⟨fun n x i z r hb ha hs hn => ?_, fun q => by simp at q⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [step hb hs, if_pos hc, options_cons, if_pos hc]
    exact Found.add (ih.1 n (fun b h => hb b (by simp [h])) ha (Seg.cons hs).2.2.1 (by simp at hn; omega))
  | case2 c cs as hc hw hne ih =>
    refine ⟨fun n x i z r hb ha hs hn => ?_, fun q => by simp at q⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h3 := (Seg.cons hs).2.2.1
    have q : (rd x (i + 1) == 15) = false := by
      cases cs with
      | nil => exact absurd rfl hne
      | cons d cs => obtain ⟨-, r, -, -⟩ := Seg.cons h3; rw [r]; exact (not15 (hb d (by simp))).1
    rw [step hb hs, if_neg hc, if_pos hw, q, options_cons, if_neg hc, if_pos hw, if_pos hne]
    simp only [Bool.false_eq_true, if_false]; rw [if_pos (Seg.pos h3 (by simp))]
    exact Found.add (ih.2 rfl n ha (past_eq h3 (fun b h => hb b (by simp [h]))).2.1 (by simp at hn; omega))
  | case3 c cs hc hw hne =>
    refine ⟨fun n x i z r hb ha hs hn => ?_, fun q => by simp at q⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hne := Decidable.not_not.1 hne; subst hne
    obtain ⟨-, h2, h4, -⟩ := Seg.cons (show Seg x (i + 1) z (15 :: []) from (Seg.cons hs).2.2.1)
    rw [step hb hs, if_neg hc, if_pos hw, h2, options_cons, if_neg hc, if_pos hw]
    rw [show i + 1 + 1 = i + 2 by rw [UInt64.add_assoc]; rfl] at h4
    simp only [show ((15 : UInt8).toUInt64 == 15) = true from rfl, if_true, if_neg (Seg.nil h4)]; rfl
  | case4 c cs hc hw hne a as ih =>
    refine ⟨fun n x i z r hb ha hs hn => ?_, fun q => by simp at q⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hne := Decidable.not_not.1 hne; subst hne
    obtain ⟨-, h2, h4, -⟩ := Seg.cons (show Seg x (i + 1) z (15 :: codeW (a :: as)) from (Seg.cons hs).2.2.1)
    rw [step hb hs, if_neg hc, if_pos hw, h2, options_cons, if_neg hc, if_pos hw]
    rw [show i + 1 + 1 = i + 2 by rw [UInt64.add_assoc]; rfl] at h4
    simp only [show ((15 : UInt8).toUInt64 == 15) = true from rfl, if_true, if_pos (Seg.pos h4 (codeW_pos _ _))]
    rw [codeW_cons] at h4 hn
    exact Found.add (ih.2 rfl n (fun b h => ha b (by simp [h])) (past_eq h4 (ha a (by simp))).2.1 (by simp at hn; omega))
  | case5 c cs as hc hw =>
    refine ⟨fun n x i z r hb ha hs hn => ?_, fun q => by simp at q⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [step hb hs, if_neg hc, if_neg hw, options_cons, if_neg hc, if_neg hw]; rfl
  | case6 =>
    have : Begins t j w F W [] := fun n x i z r _ hs hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [opts]; simp only [Seg.nil hs, decide_false, Bool.false_and, Bool.false_eq_true, if_false]; rw [show options F W [] [] = some ([], []) by rw [options.eq_def]]; exact ⟨hs, rfl⟩
    exact ⟨this.inside, fun _ => this⟩
  | case7 as =>
    have : Begins t j w F W ([45, 45] :: as) := fun n x i z r _ hs hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [codeW_cons] at hs
      obtain ⟨a1, a2, a3, -⟩ := Seg.cons hs; obtain ⟨-, b2, b3, -⟩ := Seg.cons a3; obtain ⟨-, c2, c3, -⟩ := Seg.cons b3
      rw [show i + 1 + 1 = i + 2 by rw [UInt64.add_assoc]; rfl] at c2 c3; rw [show i + 2 + 1 = i + 3 by rw [UInt64.add_assoc]; rfl] at c3
      rw [opts]; dsimp only; rw [a2, b2, c2]; simp only [a1]; rw [options.eq_def]; exact ⟨c3, rfl⟩
    exact ⟨this.inside, fun _ => this⟩
  | case8 c cs as hne ih =>
    have : Begins t j w F W ((45 :: c :: cs) :: as) := fun n x i z r ha hs hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [codeW_cons] at hs hn
      obtain ⟨a1, a2, a3, -⟩ := Seg.cons hs; obtain ⟨-, b2, b3, -⟩ := Seg.cons a3
      rw [show i + 1 + 1 = i + 2 by rw [UInt64.add_assoc]; rfl] at b3
      have hb := ha (45 :: c :: cs) (by simp)
      have q : (c.toUInt64 == 45 && rd x (i + 2) == 15) = false := by
        cases cs with
        | nil => rw [Bool.and_eq_false_iff]; left; rw [beq_eq_false_iff_ne]; exact fun z => hne ((eqn c 45 (by decide)).mp z) rfl
        | cons d cs => obtain ⟨-, r, -, -⟩ := Seg.cons b3; rw [r, (not15 (hb d (by simp))).1, Bool.and_false]
      have k : options F W [] ((45 :: c :: cs) :: as) = options F W (c :: cs) as := by
        rw [options]; exact hne
      rw [opts]; dsimp only; rw [a2, b2, k]; simp only [a1]; rw [show (c.toUInt64 != 15) = true by rw [bne, (not15 (hb c (by simp))).1]; rfl, q]
      exact ih.1 n (fun b h => hb b (by simp [h])) (fun b h => ha b (by simp [h])) a3 (by simp at hn ⊢; omega)
    exact ⟨this.inside, fun _ => this⟩
  | case9 a as h1 h2 =>
    have : Begins t j w F W (a :: as) := fun n x i z r ha hs hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have k : options F W [] (a :: as) = some ([], a :: as) := by rw [options.eq_def]; split <;> simp_all
      have q : (decide (i < z) && rd x i == 45 && rd x (i + 1) != 15) = false := by
        rw [codeW_cons] at hs
        cases a with
        | nil => obtain ⟨-, r, -, -⟩ := Seg.cons hs; rw [r]; simp
        | cons b a =>
          obtain ⟨-, r, hs', -⟩ := Seg.cons hs; rw [r]
          by_cases z : b = 45
          · subst z
            cases a with
            | nil => obtain ⟨-, r, -, -⟩ := Seg.cons hs'; rw [r]; simp
            | cons c a => exact absurd rfl (h2 c a)
          · simp [eqn, z]
      rw [opts, k]; dsimp only; rw [q]; simp only [Bool.false_eq_true, if_false]; exact ⟨hs, rfl⟩
    exact ⟨this.inside, fun _ => this⟩
/-- the other words are the last ones -/
theorem options_suffix (F W cs : Text) (as : List Text) : ∀ l ops, options F W cs as = some (l, ops) → ops <:+ as := by
  have ad : ∀ {o : UInt8 × Text} {s : Option (List (UInt8 × Text) × List Text)} {l ops}, _root_.add o s = some (l, ops) → ∃ l', s = some (l', ops) := fun {o s l ops} h => by
    cases s with | none => simp [_root_.add] at h | some p => obtain ⟨p1, p2⟩ := p; simp [_root_.add] at h; exact ⟨p1, by rw [h.2]⟩
  induction cs, as using options.induct F W with
  | case1 c cs as hc ih => intro l ops h; rw [options_cons, if_pos hc] at h; obtain ⟨l', h⟩ := ad h; exact ih _ _ h
  | case2 c cs as hc hw hne ih => intro l ops h; rw [options_cons, if_neg hc, if_pos hw, if_pos hne] at h; obtain ⟨l', h⟩ := ad h; exact ih _ _ h
  | case3 c cs hc hw hne => intro l ops h; rw [options_cons, if_neg hc, if_pos hw, if_neg hne] at h; simp at h
  | case4 c cs hc hw hne a as ih => intro l ops h; rw [options_cons, if_neg hc, if_pos hw, if_neg hne] at h; obtain ⟨l', h⟩ := ad h; exact (ih _ _ h).trans (List.suffix_cons _ _)
  | case5 c cs as hc hw => intro l ops h; rw [options_cons, if_neg hc, if_neg hw] at h; simp at h
  | case6 => intro l ops h; rw [options.eq_def] at h; simp at h; rw [← h.2]; exact List.suffix_refl _
  | case7 as => intro l ops h; rw [options.eq_def] at h; simp at h; rw [← h.2]; exact List.suffix_cons _ _
  | case8 c cs as hne ih => intro l ops h; rw [options] at h; exact (ih _ _ h).trans (List.suffix_cons _ _); exact hne
  | case9 a as h1 h2 =>
    intro l ops h; have k : options F W [] (a :: as) = some ([], a :: as) := by rw [options.eq_def]; split <;> simp_all
    rw [k] at h; simp at h; rw [← h.2]; exact List.suffix_refl _
end Call
