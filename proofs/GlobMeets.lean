-- SPDX-License-Identifier: GPL-2.0-only
import GlobFits
/-! # nano/glob.lean gives what spec/Glob.lean says -/
namespace Glob
open Step (letters)
open Prompt (nameOf)
open Path (split_at)
/-- the piece up to the first `c` -/
theorem upto_eq (c : UInt8) (l : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64}, Seg x i e l → l.length ≤ n →
    Seg x i (upto n x i e c.toUInt64) (l.takeWhile (· ≠ c)) ∧ Seg x (upto n x i e c.toUInt64) e (l.drop (l.takeWhile (· ≠ c)).length) := by
  induction l with
  | nil => intro n x i e h _
           have : upto n x i e c.toUInt64 = i := by cases n with | zero => rfl | succ n => rw [upto, if_neg h.nil]
           rw [this]; exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    rw [upto, if_pos h1, h2, List.takeWhile_cons]
    by_cases q : b = c
    · subst q; simp only [beq_self_eq_true, if_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.length_nil, List.drop_zero]
      exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
    · rw [if_neg (by simpa [u8c] using q), if_pos (by simpa using q)]
      obtain ⟨k1, k2⟩ := ih n h3 (by simpa using hn)
      exact ⟨Seg.join (a := [b]) ⟨h.1, by rw [h.2.1, h3.2.1]; simp, by simp [h4], by have := h3.le; omega⟩ k1, by simpa using k2⟩
theorem says_eq (n : Nat) : ∀ {x : List UInt8} {i e : UInt64} {l : Text} (s : UInt64), Seg x i e l → (says n x i e s = 1 ∨ says n x i e s = 0) ∧ (says n x i e s = 1 ↔ letters n s <+: l) := by
  induction n with
  | zero => intro x i e l s _; simp [says, letters]
  | succ n ih =>
    intro x i e l s h; rw [says, letters]
    by_cases s0 : s = 0
    · simp [s0]
    simp only [beq_iff_eq, s0, if_false]
    cases l with
    | nil => rw [if_neg (by simp [h.nil])]; simp
    | cons b l =>
      obtain ⟨h1, h2, h3, h4⟩ := h.cons
      have e1 : (decide (i < e) && rd x i == s &&& 255) = decide ((s &&& 255).toUInt8 = b) := by
        rw [h2, Bool.eq_iff_iff]; simp only [h1, decide_true, Bool.true_and, beq_iff_eq, decide_eq_true_eq]
        rw [eqn b (s &&& 255) (by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]; exact eq_comm
      rw [e1]
      by_cases q : (s &&& 255).toUInt8 = b
      · rw [if_pos (by simpa using q)]; obtain ⟨k1, k2⟩ := ih (s >>> 8) h3
        exact ⟨k1, k2.trans (by rw [List.cons_prefix_cons]; simp [q])⟩
      · rw [if_neg (by simpa using q)]; exact ⟨.inr rfl, fun z => absurd z (by decide), fun z => absurd (List.cons_prefix_cons.1 z).1 q⟩
theorem digits1_eq (l : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64}, Seg x i e l → l.length ≤ n → digits1 n x i e = if l.all Shell.digit then 1 else 0 := by
  induction l with
  | nil => intro n x i e h _; cases n with | zero => rfl | succ n => rw [digits1, if_neg h.nil]; rfl
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨h1, h2, h3, h4⟩ := h.cons
    have d : (decide (48 ≤ b.toUInt64) && decide (b.toUInt64 ≤ 57)) = Shell.digit b := allBytes (P := fun b => (decide (48 ≤ b.toUInt64) && decide (b.toUInt64 ≤ 57)) = Shell.digit b) (by decide +kernel) b
    rw [digits1, if_pos h1, h2, d, List.all_cons]
    cases Shell.digit b with
    | true => rw [if_pos rfl, ih n h3 (by simpa using hn)]; rfl
    | false => rfl
/-- a word of known letters is the whole piece -/
theorem says_all {x : List UInt8} {i e : UInt64} {l : Text} (s : UInt64) (h : Seg x i e l) (k : UInt64) (hk : k.toNat = (letters 8 s).length) :
    (e - i == k && says 8 x i e s == 1) = decide (l = letters 8 s) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, (says_eq 8 s h).2]
  rw [← UInt64.toNat_inj, h.size, hk]
  exact ⟨fun ⟨a, b⟩ => (b.eq_of_length a.symm).symm, fun a => by rw [a]; exact ⟨rfl, List.prefix_refl _⟩⟩
theorem isDir_eq {x : List UInt8} {s a : UInt64} {w : Text} (h : Seg x s a w) : isDir x s a = if w = txt "dir" then 1 else 0 := by
  have k := says_all 0x726964 h 3 (by decide)
  rw [show letters 8 0x726964 = txt "dir" by decide +kernel] at k
  unfold isDir
  by_cases q : a - s = 3
  · rw [if_pos (by simpa using q)]; rw [q] at k
    rcases (says_eq 8 0x726964 h).1 with z | z <;> rw [z] at k ⊢ <;> by_cases d : w = txt "dir" <;> simp [d] at k ⊢
  · rw [if_neg (by simpa using q), if_neg (fun d => by rw [d] at k; simp [q] at k)]
/-- **the name in a line**: the first word ends at `a`, the name begins behind the blank -/
theorem nameEnd_eq {x : List UInt8} {s j : UInt64} {l : Text} (h : Seg x s j l) :
    let a := upto (len' x) x s j 32
    match nameOf l with
    | none => nameEnd x s j a = 0
    | some n => Seg x (a + 1) (nameEnd x s j a) n ∧ n ≠ [] ∧ nameEnd x s j a ≠ 0 ∧ (nameEnd x s j a).toNat ≤ j.toNat := by
  intro a
  suffices G : (nameOf l = none ∧ nameEnd x s j a = 0) ∨ ∃ n, nameOf l = some n ∧ Seg x (a + 1) (nameEnd x s j a) n ∧ n ≠ [] ∧ nameEnd x s j a ≠ 0 ∧ (nameEnd x s j a).toNat ≤ j.toNat by
    rcases G with ⟨g, g'⟩ | ⟨n, g, g'⟩ <;> rw [g] <;> exact g'
  obtain ⟨h1, h2⟩ := upto_eq 32 l (len' x) h h.fuel
  change Seg x s a _ at h1; change Seg x a j _ at h2
  generalize hw : l.takeWhile (· ≠ 32) = w at *
  have as : a = s ↔ w = [] := h1.empty_iff'
  unfold nameEnd
  have S : ∀ r n m, (l.drop w.length).tail = r → r.takeWhile (· ≠ 32) = n → (if w = txt "dir" then n.dropLast else n) = m →
      ((w = txt "dir" ∨ (w ≠ [] ∧ w.all Shell.digit = true)) ∧ (r.drop n.length = [] ∨ txt " long " <+: r.drop n.length) ∧ m ≠ [] ∧ m ≠ txt "\\x2e" ∧ m ≠ txt "\\x2e\\x2e" → nameOf l = some m) ∧
      (¬ ((w = txt "dir" ∨ (w ≠ [] ∧ w.all Shell.digit = true)) ∧ (r.drop n.length = [] ∨ txt " long " <+: r.drop n.length) ∧ m ≠ [] ∧ m ≠ txt "\\x2e" ∧ m ≠ txt "\\x2e\\x2e") → nameOf l = none) := by
    intro r n m e1 e2 e3; subst hw e1 e2 e3; unfold nameOf; exact ⟨fun c => if_pos c, fun c => if_neg c⟩
  cases hd : l.drop w.length with
  | nil =>
    rw [hd] at h2 S
    rw [if_pos (by simp [h2.nil])]; exact .inl ⟨(S _ _ _ rfl rfl rfl).2 (by simp), rfl⟩
  | cons b r =>
    rw [hd] at h2 S; obtain ⟨g1, g2, g3, g4⟩ := h2.cons
    have S := S r _ _ rfl rfl rfl
    by_cases w0 : w = []
    · rw [if_pos (by simp [as.2 w0])]; exact .inl ⟨S.2 (by rw [w0]; intro z; rcases z.1 with z | z; exact absurd z (by decide); exact z.1 rfl), rfl⟩
    rw [if_neg (by simp [g1, as, w0])]
    obtain ⟨z1, z2⟩ := upto_eq 32 r (len' x) g3 g3.fuel
    have b32 : (32 : UInt8).toUInt64 = 32 := rfl
    rw [b32] at z1 z2
    generalize r.takeWhile (· ≠ 32) = n at *
    generalize upto (len' x) x (a + 1) j 32 = z at *
    rw [isDir_eq h1, digits1_eq w (len' x) h1 h1.fuel]
    have long : (decide (z < j) && says 8 x z j 0x20676e6f6c20 == 0) = !decide (r.drop n.length = [] ∨ txt " long " <+: r.drop n.length) := by
      obtain ⟨k1, k2⟩ := says_eq 8 0x20676e6f6c20 z2
      rw [show letters 8 0x20676e6f6c20 = txt " long " by decide +kernel] at k2
      by_cases e0 : r.drop n.length = []
      · have := z2.empty_iff.2 e0; simp [e0, this]
      · have := z2.pos e0
        rcases k1 with k | k <;> simp only [k, this, e0] at k2 ⊢ <;> simp at k2 ⊢ <;> exact k2
    dsimp only
    rw [long]
    have dot : ∀ {q : UInt64} {m : Text}, Seg x (a + 1) q m → (q - (a + 1) == 4 && says 8 x (a + 1) q 0x6532785c == 1) = decide (m = txt "\\x2e") ∧
        (q - (a + 1) == 8 && says 8 x (a + 1) q 0x6532785c6532785c == 1) = decide (m = txt "\\x2e\\x2e") := fun h =>
      ⟨(says_all _ h 4 (by decide +kernel)).trans (by rw [show letters 8 0x6532785c = txt "\\x2e" by decide +kernel]), (says_all _ h 8 (by decide +kernel)).trans (by rw [show letters 8 0x6532785c6532785c = txt "\\x2e\\x2e" by decide +kernel])⟩
    have big : ∀ {q : UInt64} {m : Text}, Seg x (a + 1) q m → m ≠ [] → q ≠ 0 := fun h h' z => by have := h.pos h'; rw [z, lt64] at this; simp at this
    by_cases kind : w = txt "dir" ∨ (w ≠ [] ∧ w.all Shell.digit = true)
    · rw [if_neg (by rcases kind with k | k; simp [k]; simp [k.2])]
      by_cases r0 : r.drop n.length = [] ∨ txt " long " <+: r.drop n.length
      · rw [if_neg (by rw [decide_eq_true r0]; decide)]
        by_cases n0 : n = []
        · rw [if_pos (by simpa using z1.empty_iff'.2 n0)]; exact .inl ⟨S.2 (by simp [n0]), rfl⟩
        rw [if_neg (by simpa using fun q => n0 (z1.empty_iff'.1 q))]
        have E : ∃ q, (if (if w = txt "dir" then (1 : UInt64) else 0) == 1 then z - 1 else z) = q ∧ Seg x (a + 1) q (if w = txt "dir" then n.dropLast else n) ∧ q.toNat ≤ j.toNat := by
          refine ⟨_, rfl, ?_⟩
          by_cases d : w = txt "dir"
          · simp only [d, if_true, beq_self_eq_true]
            have k := (z1.of_eq (List.dropLast_concat_getLast n0).symm).snoc
            exact ⟨k.2.2, by have := k.2.2.le; have := z1.le; have := z2.le; have := List.length_pos_iff.2 n0; simp only [List.length_dropLast] at *; omega⟩
          · simp only [d, if_false]; exact ⟨z1, by have := z2.le; show z.toNat ≤ _; omega⟩
        obtain ⟨q, e1, e2, e3⟩ := E
        rw [e1]; generalize (if w = txt "dir" then n.dropLast else n) = m at *
        by_cases m0 : m = []
        · rw [if_pos (by simpa using e2.empty_iff'.2 m0)]; exact .inl ⟨S.2 (by simp [m0]), rfl⟩
        rw [if_neg (by simpa using fun q => m0 (e2.empty_iff'.1 q)), (dot e2).1, (dot e2).2]
        by_cases m1 : m = txt "\\x2e"
        · rw [if_pos (by simpa using m1)]; exact .inl ⟨S.2 (by simp [m1]), rfl⟩
        by_cases m2 : m = txt "\\x2e\\x2e"
        · rw [if_neg (by simpa using m1), if_pos (by simpa using m2)]; exact .inl ⟨S.2 (by simp [m2]), rfl⟩
        rw [if_neg (by simpa using m1), if_neg (by simpa using m2)]
        exact .inr ⟨m, S.1 ⟨kind, r0, m0, m1, m2⟩, e2, m0, big e2 m0, e3⟩
      · rw [if_pos (by rw [decide_eq_false r0]; rfl)]; exact .inl ⟨S.2 (fun z => r0 z.2.1), rfl⟩
    · rw [if_pos (by simp only [not_or, not_and] at kind; simp [kind.1, kind.2 w0])]; exact .inl ⟨S.2 (fun z => kind z.1), rfl⟩
/-- the name in a line, if it fits -/
theorem hit_eq {x : List UInt8} {p pe s j : UInt64} {pt l : Text} (hp : Seg x p pe pt) (h0 : rd x pe = 0) (hz : 0 ∉ pt) (h : Seg x s j l) (far : pe.toNat < s.toNat) :
    let a := upto (len' x) x s j 32
    match (nameOf l).filter (fitting pt) with
    | none => hit x p s j a = 0
    | some n => Seg x (a + 1) (hit x p s j a) n ∧ n ≠ [] ∧ hit x p s j a ≠ 0 := by
  intro a
  have k := nameEnd_eq h; dsimp only at k; change match nameOf l with | none => nameEnd x s j a = 0 | some n => Seg x (a + 1) (nameEnd x s j a) n ∧ n ≠ [] ∧ nameEnd x s j a ≠ 0 ∧ (nameEnd x s j a).toNat ≤ j.toNat at k
  unfold hit; dsimp only
  cases hn : nameOf l with
  | none => rw [hn] at k; dsimp only at k; simp [k]
  | some n =>
    rw [hn] at k; obtain ⟨k1, k2, k3, k4⟩ := k
    generalize nameEnd x s j a = e at *
    rw [if_neg (by simpa using k3)]
    have sa : s.toNat ≤ a.toNat := by have := (upto_eq 32 l (len' x) h h.fuel).1.le; have q : (32 : UInt8).toUInt64 = 32 := rfl; rw [q] at this; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq this.1)
    have a1 : s.toNat < (a + 1).toNat ∨ a.toNat + 1 = 2 ^ 64 := by rw [UInt64.toNat_add]; have := a.toNat_lt; simp only [UInt64.reduceToNat]; omega
    have fuel : pt.length + n.length < len' x := by
      have := hp.le; have := k1.le; have := h.le; unfold len'
      rcases a1 with a1 | a1
      · omega
      · have := (upto_eq 32 l (len' x) h h.fuel).1.le; have q : (32 : UInt8).toUInt64 = 32 := rfl; rw [q] at this; change s.toNat + _ = a.toNat ∧ a.toNat ≤ _ ∧ _ at this; omega
    obtain ⟨f1, f2⟩ := fit_eq (len' x) (f := 0) hp h0 hz k1 fuel
    have hd1 : (rd x (a + 1) == 46) = decide (n.head? = some 46) := by
      cases n with | nil => exact absurd rfl k2 | cons b n => rw [k1.cons.2.1, Bool.eq_iff_iff]; simp [eqn]
    have hd2 : (rd x p != 46) = !decide (pt.head? = some 46) := by
      cases pt with
      | nil => rw [hp.nil_eq, h0]; rfl
      | cons b n => rw [hp.cons.2.1, Bool.eq_iff_iff]; simp [eqn]
    rw [hd1, hd2]
    have ft : fitting pt n = decide (F pt n = true ∧ (n.head? = some 46 → pt.head? = some 46)) := rfl
    rw [Option.filter_some, ft]
    by_cases d : n.head? = some 46 ∧ ¬ pt.head? = some 46
    · rw [if_neg (fun z => d.2 ((of_decide_eq_true z).2 d.1)), if_pos (by rw [decide_eq_true d.1, decide_eq_false d.2]; rfl)]
    · have d' : n.head? = some 46 → pt.head? = some 46 := fun z => Classical.byContradiction fun q => d ⟨z, q⟩
      have D : ¬ (decide (n.head? = some 46) && !decide (pt.head? = some 46)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; exact d
      by_cases g : F pt n = true
      · rw [if_pos (decide_eq_true ⟨g, d'⟩), if_neg D, if_pos (by simpa using f2.2 (.inl g))]; exact ⟨k1, k2, k3⟩
      · rw [if_neg (fun z => g (of_decide_eq_true z).1), if_neg D, if_neg (by simpa using fun z => (f2.1 z).elim g (fun z => absurd z.1 (by decide)))]
theorem take_whole (c : UInt8) (l : Text) (h : c ∉ l) : l.takeWhile (· ≠ c) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.mem_cons, not_or] at h; rw [List.takeWhile_cons, if_pos (by simpa using Ne.symm h.1), ih h.2]
/-- the names that a text of lines gives, the directory in front -/
def gives (dir pt : Text) (l : Text) : List Text := (((nameOf l).filter (fitting pt)).map (dir ++ ·)).toList
theorem found_none {t : Text} (h : 10 ∉ t) (dir pt) : found dir pt t = gives dir pt t := by
  have : t.splitOn 10 = [t] := by rw [split_at, if_neg h]
  unfold found Prompt.namesIn gives; rw [this, List.filterMap_cons]; cases nameOf t with
  | none => rfl
  | some n => simp only [List.filterMap_nil, Option.filter_some, List.filter_cons, List.filter_nil]; split <;> rfl
theorem found_line {a : Text} (h : 10 ∉ a) (b dir pt : Text) : found dir pt (a ++ 10 :: b) = gives dir pt a ++ found dir pt b := by
  have tw : (a ++ 10 :: b).takeWhile (· != 10) = a := by rw [List.takeWhile_append_of_pos (fun c hc => by simp only [bne_iff_ne]; rintro rfl; exact h hc)]; simp
  have dw : (a ++ 10 :: b).dropWhile (· != 10) = 10 :: b := by rw [List.dropWhile_append_of_pos (fun c hc => by simp only [bne_iff_ne]; rintro rfl; exact h hc)]; simp
  have : (a ++ 10 :: b).splitOn 10 = a :: b.splitOn 10 := by rw [split_at, if_pos (by simp), tw, dw]; rfl
  unfold found Prompt.namesIn gives; rw [this, List.filterMap_cons]; cases nameOf a with
  | none => rfl
  | some n => simp only [Option.filter_some, List.filter_cons]; split <;> simp
/-- a line of the text, and where it ends -/
theorem line_at {x : List UInt8} {s : UInt64} {t : Text} (h : Seg x s (len x) t) (h0 : t ≠ []) :
    (∃ a b, t = a ++ 10 :: b ∧ 10 ∉ a ∧ Seg x s (upto (len' x) x s (len x) 10) a ∧ Seg x (upto (len' x) x s (len x) 10 + 1) (len x) b) ∨
    (10 ∉ t ∧ Seg x s (upto (len' x) x s (len x) 10) t ∧ ¬ upto (len' x) x s (len x) 10 + 1 < len x) := by
  obtain ⟨k1, k2⟩ := upto_eq 10 t (len' x) h h.fuel
  have q : (10 : UInt8).toUInt64 = 10 := rfl
  rw [q] at k1 k2; generalize upto (len' x) x s (len x) 10 = j at *
  rcases lineCases t with c | ⟨a, b, rfl, ha⟩
  · have : t.takeWhile (· ≠ 10) = t := take_whole 10 t c
    rw [this] at k1; refine .inr ⟨c, k1, ?_⟩
    have e : j = len x := k1.end_unique h
    rw [e, lt64, UInt64.toNat_add]; have := h.le; simp only [UInt64.reduceToNat]; omega
  · have : (a ++ 10 :: b).takeWhile (· ≠ 10) = a := by
      rw [List.takeWhile_append_of_pos (fun c hc => by simpa using fun z : c = 10 => ha (z ▸ hc))]; simp
    rw [this] at k1 k2; exact .inl ⟨a, b, rfl, ha, k1, (k2.of_eq (show _ = 10 :: b by simp)).cons.2.2.1⟩
section
variable {x : List UInt8} {d pe : UInt64} {dir pt : Text} (hd : Seg x 0 d dir) (hp : Seg x (d + 1) pe pt) (h0 : rd x pe = 0) (hz : 0 ∉ pt)
include hd hp h0 hz
theorem minus_eq {a e : UInt64} {n : Text} (h : Seg x (a + 1) e n) (hn : n ≠ []) : (rd x (if d == 0 then a + 1 else 0) == 45) = decide ((dir ++ n).head? = some 45) := by
  have q : d = 0 ↔ dir = [] := hd.empty_iff'
  cases dir with
  | nil => rw [if_pos (by simpa using q.2 rfl)]; cases n with | nil => exact absurd rfl hn | cons b n => rw [h.cons.2.1, Bool.eq_iff_iff]; simp [eqn]
  | cons b r => rw [if_neg (by simp [q]), hd.cons.2.1, Bool.eq_iff_iff]; simp [eqn]
theorem scan_eq (n : Nat) : ∀ (t : Text) (s r : UInt64), Seg x s (len x) t → pe.toNat < s.toNat → t.length < n →
    scan n x d (d + 1) s r = if (found dir pt t).any (·.head? = some 45) then 2 else if found dir pt t = [] then r else 0 := by
  induction n with
  | zero => intro t s r _ _ h; omega
  | succ n ih =>
    intro t s r h far hn
    rw [scan]
    by_cases t0 : t = []
    · subst t0; rw [if_neg h.nil, found_none (by simp)]; rfl
    rw [if_pos (h.pos t0)]; dsimp only
    -- one line, then the rest
    have step : ∀ (a : Text) (R : List Text), Seg x s (upto (len' x) x s (len x) 10) a → (∀ r, scan n x d (d + 1) (upto (len' x) x s (len x) 10 + 1) r = if R.any (·.head? = some 45) then 2 else if R = [] then r else 0) →
        (if (hit x (d + 1) s (upto (len' x) x s (len x) 10) (upto (len' x) x s (upto (len' x) x s (len x) 10) 32) == 0) = true then scan n x d (d + 1) (upto (len' x) x s (len x) 10 + 1) r
          else if (rd x (if (d == 0) = true then upto (len' x) x s (upto (len' x) x s (len x) 10) 32 + 1 else 0) == 45) = true then 2 else scan n x d (d + 1) (upto (len' x) x s (len x) 10 + 1) 0) =
        if (gives dir pt a ++ R).any (·.head? = some 45) then 2 else if gives dir pt a ++ R = [] then r else 0 := by
      intro a R ha rest
      have k := hit_eq hp h0 hz ha far; dsimp only at k
      unfold gives
      cases hg : (nameOf a).filter (fitting pt) with
      | none => rw [hg] at k; dsimp only at k; rw [k, if_pos (by decide), rest]; rfl
      | some m =>
        rw [hg] at k; obtain ⟨k1, k2, k3⟩ := k
        rw [if_neg (by simpa using k3), minus_eq hd hp h0 hz k1 k2, rest]
        by_cases q : (dir ++ m).head? = some 45
        · rw [if_pos (by simpa using q), if_pos (by simp [q])]
        · rw [if_neg (by simpa using q)]; simp only [Option.map_some, Option.toList_some, List.singleton_append, List.any_cons, q, decide_false, Bool.false_or, reduceCtorEq, if_false]
          split
          · rfl
          · split <;> rfl
    rcases line_at h t0 with ⟨a, b, rfl, ha, l1, l2⟩ | ⟨ht, l1, l2⟩
    · rw [found_line ha]; exact step a _ l1 fun r => ih b _ r l2 (by have := l1.le; have := l2.le; simp only [List.length_append, List.length_cons] at *; have := h.le; simp only [List.length_append, List.length_cons] at *; omega) (by simp only [List.length_append, List.length_cons] at hn; omega)
    · rw [found_none ht, ← List.append_nil (gives dir pt t)]
      exact step t [] l1 fun r => by cases n with | zero => rfl | succ n => rw [scan, if_neg l2]; rfl
theorem go_eq (n : Nat) : ∀ (t : Text) (s : UInt64) (o : List UInt8), Seg x s (len x) t → pe.toNat < s.toNat → t.length < n →
    go n x d (d + 1) s o = o ++ (found dir pt t).flatMap (· ++ [10]) := by
  induction n with
  | zero => intro t s o _ _ h; omega
  | succ n ih =>
    intro t s o h far hn
    rw [go]
    by_cases t0 : t = []
    · subst t0; rw [if_neg h.nil, found_none (by simp), show gives dir pt [] = [] from rfl]; simp
    rw [if_pos (h.pos t0)]; dsimp only
    have step : ∀ (a : Text), Seg x s (upto (len' x) x s (len x) 10) a →
        (if (hit x (d + 1) s (upto (len' x) x s (len x) 10) (upto (len' x) x s (upto (len' x) x s (len x) 10) 32) == 0) = true then o
          else put (copy (len' x) x (upto (len' x) x s (upto (len' x) x s (len x) 10) 32 + 1) (hit x (d + 1) s (upto (len' x) x s (len x) 10) (upto (len' x) x s (upto (len' x) x s (len x) 10) 32)) (copy (len' x) x 0 d o)) 10) =
        o ++ (gives dir pt a).flatMap (· ++ [10]) := by
      intro a ha
      have k := hit_eq hp h0 hz ha far; dsimp only at k
      unfold gives
      cases hg : (nameOf a).filter (fitting pt) with
      | none => rw [hg] at k; dsimp only at k; rw [k]; simp
      | some m =>
        rw [hg] at k; obtain ⟨k1, k2, k3⟩ := k
        rw [if_neg (by simpa using k3), copy_all k1, copy_all hd, put_eq]; simp
    rcases line_at h t0 with ⟨a, b, rfl, ha, l1, l2⟩ | ⟨ht, l1, l2⟩
    · rw [found_line ha, step a l1, ih b _ _ l2 (by have := l1.le; have := l2.le; have := h.le; simp only [List.length_append, List.length_cons] at *; omega) (by simp only [List.length_append, List.length_cons] at hn; omega)]
      simp
    · rw [found_none ht, step t l1]; cases n with | zero => rfl | succ n => rw [go, if_neg l2]
end
/-- **`glob` gives what the specification says**: `dir` the directory as it was typed, `pt` the pattern, `t` the directory as text -/
theorem glob_eq (dir pt t : Text) (hd : 0 ∉ dir) (hp : 0 ∉ pt) (hb : (dir ++ 0 :: pt ++ 0 :: t).length < 2 ^ 32) : m (dir ++ 0 :: pt ++ 0 :: t) = spec dir pt t := by
  generalize hx : dir ++ 0 :: pt ++ 0 :: t = x at *
  have A : Seg x 0 (len x) (dir ++ 0 :: (pt ++ 0 :: t)) := (Seg.all x hb).of_eq (by rw [← hx]; simp)
  have first : ∀ (a b : Text) (i : UInt64), 0 ∉ a → Seg x i (len x) (a ++ 0 :: b) → Seg x i (upto (len' x) x i (len x) 0) a ∧ rd x (upto (len' x) x i (len x) 0) = 0 ∧ Seg x (upto (len' x) x i (len x) 0 + 1) (len x) b := fun a b i ha h => by
    obtain ⟨k1, k2⟩ := upto_eq 0 _ (len' x) h h.fuel
    have q : (0 : UInt8).toUInt64 = 0 := rfl
    have tw : (a ++ 0 :: b).takeWhile (· ≠ 0) = a := by rw [List.takeWhile_append_of_pos (fun c hc => by simpa using fun z : c = 0 => ha (z ▸ hc))]; simp
    rw [q, tw] at k1 k2; have := (k2.of_eq (show _ = 0 :: b by simp)).cons; exact ⟨k1, this.2.1, this.2.2.1⟩
  obtain ⟨d1, d2, d3⟩ := first dir _ 0 hd A
  unfold m; dsimp only
  generalize upto (len' x) x 0 (len x) 0 = d at *
  obtain ⟨p1, p2, p3⟩ := first pt t _ hp d3
  generalize upto (len' x) x (d + 1) (len x) 0 = b at *
  have far : b.toNat < (b + 1).toNat := by
    obtain ⟨k, k1, k2⟩ := (d3.of_eq (show pt ++ 0 :: t = pt ++ (0 :: t) from rfl)).append
    have : b = k := p1.end_unique k1
    rw [this, k2.cons.2.2.2]; omega
  have fuel : t.length < len' x := by unfold len'; rw [← hx]; simp; omega
  rw [scan_eq d1 p1 p2 hp (len' x) t _ 1 p3 far fuel, spec]
  by_cases l0 : found dir pt t = []
  · rw [l0]; rfl
  rw [if_neg l0, if_neg l0]
  by_cases q : (found dir pt t).any (·.head? = some 45) = true
  · rw [if_pos q, if_pos q]; rfl
  · rw [if_neg q, if_neg q, if_pos (by decide), go_eq d1 p1 p2 hp (len' x) t _ _ p3 far fuel]; rfl
end Glob
