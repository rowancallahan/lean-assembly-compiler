-- SPDX-License-Identifier: GPL-2.0-only
import CallSave
/-! # nano/next/call.lean: its loops over the words
The words of a pipeline are bytes, each word with a 15 behind it; `codeW` of proofs/ShellOpen.lean. -/
namespace Call
open Script (codeW fuel fuel')
local notation "ok" => Script.big
/-- all bytes of a word -/
abbrev Big (w : Text) : Prop := ∀ b ∈ w, ok b
theorem not15 {b : UInt8} (h : ok b) : (b.toUInt64 == 15) = false ∧ (b.toUInt64 != 11) = true ∧ (b.toUInt64 != 21) = true := by
  have e : ∀ c : UInt8, ¬ ok c → b ≠ c := fun c hc q => hc (q ▸ h)
  have a := e 15 (by unfold Script.big; decide); have b' := e 11 (by unfold Script.big; decide); have c := e 21 (by unfold Script.big; decide)
  refine ⟨?_, ?_, ?_⟩ <;> simp [eqn, a, b', c]
theorem ending_eq (w : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : Text}, Seg x i e (w ++ 15 :: r) → 15 ∉ w → w.length < n → Seg x i (ending n x i) w ∧ Seg x (ending n x i + 1) e r ∧ rd x (ending n x i) = 15 := by
  induction w with
  | nil => intro n x i e r h _ hn
           obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨h1, h2, h3, -⟩ := Seg.cons h
           rw [ending, h2, if_pos (by decide)]; exact ⟨Seg.none h.1 (by have := h.le; omega), h3, h2⟩
  | cons b w ih =>
    intro n x i e r h hw hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨h1, h2, h3, h4⟩ := Seg.cons h
    simp only [List.mem_cons, not_or] at hw
    rw [ending, h2, if_neg (by simp [eqn, Ne.symm hw.1])]
    obtain ⟨k1, k2, k3⟩ := ih n h3 hw.2 (by simpa using hn)
    exact ⟨Seg.join (a := [b]) ⟨h.1, by rw [h.2.1, h3.2.1]; simp, by simp [h4], by have := h3.le; omega⟩ k1, k2, k3⟩
theorem seg_len {x : List UInt8} {i e : UInt64} {l : Text} (h : Seg x i e l) : l.length ≤ len' x := h.fuel
theorem Big.not15 {w : Text} (h : Big w) : (15 : UInt8) ∉ w := fun q => absurd (h 15 q) (by unfold Script.big; decide)
theorem past_any {x : List UInt8} {i e : UInt64} {w r : Text} (h : Seg x i e (w ++ 15 :: r)) (hw : 15 ∉ w) : Seg x i (past x i - 1) w ∧ Seg x (past x i) e r ∧ rd x (past x i - 1) = 15 := by
  have := seg_len h; simp at this
  obtain ⟨a, b, c⟩ := ending_eq w (len' x) h hw (by omega)
  unfold past; rw [UInt64.add_sub_cancel]; exact ⟨a, b, c⟩
theorem past_eq {x : List UInt8} {i e : UInt64} {w r : Text} (h : Seg x i e (w ++ 15 :: r)) (hw : Big w) : Seg x i (past x i - 1) w ∧ Seg x (past x i) e r ∧ rd x (past x i - 1) = 15 := past_any h hw.not15
theorem codeW_cons (w : Text) (ws : List Text) : codeW (w :: ws) = w ++ 15 :: codeW ws := by simp [codeW]
theorem codeW_app (a b : List Text) : codeW (a ++ b) = codeW a ++ codeW b := by simp [codeW]
theorem codeW_len (ws : List Text) : (codeW ws).length = Shell.size ws := by induction ws with | nil => rfl | cons w ws ih => rw [codeW_cons, List.length_append, List.length_cons, ih]; simp [Shell.size]; omega
/-- a sign, or the end -/
def Stops (r : Text) : Prop := r = [] ∨ ∃ b r', r = b :: r' ∧ (b = 11 ∨ b = 21)
theorem last_letters (l : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : Text}, Seg x i e (l ++ r) → (∀ b ∈ l, b ≠ 11 ∧ b ≠ 21) → Stops r → l.length ≤ n → Seg x i (last n x i e) l ∧ Seg x (last n x i e) e r := by
  induction l with
  | nil =>
    intro n x i e r h _ hr _
    have : last n x i e = i := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [last]; rcases hr with rfl | ⟨b, r', rfl, hb⟩
        · rw [if_neg (by have := Seg.nil h; simp [this])]
        · obtain ⟨-, h2, -, -⟩ := Seg.cons h; rw [h2]; rcases hb with rfl | rfl <;> simp
    rw [this]; exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
  | cons b l ih =>
    intro n x i e r h hw hr hn; obtain ⟨n, rfl⟩ := fuel' hn (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := Seg.cons h; have q := hw b (by simp)
    rw [last, h2, if_pos (by simp [h1, eqn, q.1, q.2])]
    obtain ⟨k1, k2⟩ := ih n h3 (fun c hc => hw c (by simp [hc])) hr (by simpa using hn)
    exact ⟨Seg.join (a := [b]) ⟨h.1, by rw [h.2.1, h3.2.1]; simp, by simp [h4], by have := h3.le; omega⟩ k1, k2⟩
theorem codeW_mem {ws : List Text} (hw : ∀ w ∈ ws, Big w) : ∀ b ∈ codeW ws, b = 15 ∨ ok b := by
  intro b hb; obtain ⟨w, h1, h2⟩ := List.mem_flatMap.1 hb; rcases List.mem_append.1 h2 with q | q
  · exact .inr (hw w h1 b q)
  · exact .inl (by simpa using q)
theorem last_eq {ws : List Text} {x : List UInt8} {i e : UInt64} {r : Text} (h : Seg x i e (codeW ws ++ r)) (hw : ∀ w ∈ ws, Big w) (hr : Stops r) : Seg x i (last (len' x) x i e) (codeW ws) ∧ Seg x (last (len' x) x i e) e r := by
  refine last_letters _ _ h (fun b hb => ?_) hr (by have := seg_len h; simp at this; omega)
  rcases codeW_mem hw b hb with rfl | q
  · decide
  · exact ⟨fun z => by rw [z] at q; exact absurd q (by unfold Script.big; decide), fun z => by rw [z] at q; exact absurd q (by unfold Script.big; decide)⟩
theorem count_letters (l : Text) : ∀ (n : Nat) {x : List UInt8} {i e k : UInt64}, Seg x i e l → l.length ≤ n → count n x i e k = k + UInt64.ofNat (l.count 15) := by
  induction l with
  | nil => intro n x i e k h _; cases n with | zero => simp [count] | succ n => rw [count, if_neg h.nil]; simp
  | cons b l ih =>
    intro n x i e k h hn; obtain ⟨n, rfl⟩ := fuel h hn (by simp); obtain ⟨h1, h2, h3, -⟩ := h.cons
    rw [count, if_pos h1, h2, ih n h3 (by simpa using hn)]
    by_cases q : b = 15
    · subst q; rw [if_pos (by decide), List.count_cons_self, UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.1; simp [UInt64.toNat_add]; omega
    · rw [if_neg (by simp [eqn, q]), List.count_cons_of_ne q]
theorem count_codeW {ws : List Text} (hw : ∀ w ∈ ws, Big w) : (codeW ws).count 15 = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have : w.count 15 = 0 := List.count_eq_zero.2 fun q => absurd (hw w (by simp) 15 q) (by unfold Script.big; decide)
    rw [codeW_cons, List.count_append, this, List.count_cons_self, ih fun u hu => hw u (by simp [hu])]; simp
theorem count_eq {ws : List Text} {x : List UInt8} {i e : UInt64} (h : Seg x i e (codeW ws)) (hw : ∀ w ∈ ws, Big w) : count (len' x) x i e 0 = UInt64.ofNat ws.length := by
  rw [count_letters _ _ h h.fuel, count_codeW hw]; simp
theorem size_ge (ws : List Text) : ws.length ≤ Shell.size ws := by induction ws with | nil => simp | cons w ws ih => simp [Shell.size] at *; omega
theorem count_nat {ws : List Text} {x : List UInt8} {i e : UInt64} (h : Seg x i e (codeW ws)) (hw : ∀ w ∈ ws, Big w) : (count (len' x) x i e 0).toNat = ws.length := by
  have a := h.le; have b := size_ge ws; rw [codeW_len] at a; rw [count_eq h hw, UInt64.toNat_ofNat']; omega
/-- as a tool gets them: with a 0 -/
theorem words_letters (l : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} (o : Text), Seg x i e l → l.length ≤ n → words n x i e o = o ++ l.map fun b => if b = 15 then 0 else b := by
  induction l with
  | nil => intro n x i e o h _; cases n with | zero => simp [words] | succ n => rw [words, if_neg h.nil]; simp
  | cons b l ih =>
    intro n x i e o h hn; obtain ⟨n, rfl⟩ := fuel h hn (by simp); obtain ⟨h1, h2, h3, -⟩ := h.cons
    rw [words, if_pos h1, h2, ih n _ h3 (by simpa using hn), put_eq]
    by_cases q : b = 15
    · subst q; simp
    · rw [if_neg (by simp [eqn, q])]; simp [q]
theorem words_eq {ws : List Text} {x : List UInt8} {i e : UInt64} (h : Seg x i e (codeW ws)) (hw : ∀ w ∈ ws, Big w) (o : Text) : words (len' x) x i e o = o ++ _root_.words ws := by
  rw [words_letters _ _ o h h.fuel]; congr 1
  clear h; induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [codeW_cons, List.map_append, List.map_cons, ih fun u hu => hw u (by simp [hu])]
    have : (w.map fun b => if b = 15 then 0 else b) = w := by
      refine (List.map_congr_left (g := id) fun b hb => if_neg fun q => absurd (hw w (by simp) b hb) (by rw [q]; unfold Script.big; decide)).trans (List.map_id w)
    rw [this]; simp [_root_.words]
theorem no_zero {w : Text} (h : Big w) : (0 : UInt8) ∉ w := fun q => absurd (h 0 q) (by unfold Script.big; decide)
/-- is there a `-`? -/
theorem minus_eq (ws : List Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64}, Seg x i e (codeW ws) → (∀ w ∈ ws, Big w) → ws.length ≤ n → (minus n x i e == 1) = decide ([45] ∈ ws) := by
  induction ws with
  | nil => intro n x i e h _ _; cases n with | zero => rfl | succ n => rw [minus, if_neg (Seg.nil h)]; rfl
  | cons w ws ih =>
    intro n x i e h hw hn; obtain ⟨n, rfl⟩ := fuel' hn (by simp)
    rw [codeW_cons] at h; have hi : i < e := h.pos (by simp)
    obtain ⟨k1, k2, k3⟩ := past_eq h (hw w (by simp))
    have t : (rd x i == 45 && rd x (i + 1) == 15) = decide (w = [45]) := by
      cases w with
      | nil => obtain ⟨-, r, -, -⟩ := Seg.cons h; rw [r]; rfl
      | cons b w =>
        obtain ⟨-, r, h', -⟩ := Seg.cons h; rw [r]
        cases w with
        | nil => obtain ⟨-, r', -, -⟩ := Seg.cons h'; rw [r', Bool.eq_iff_iff]; simp [eqn]
        | cons c w => obtain ⟨-, r', -, -⟩ := Seg.cons h'; rw [r', (not15 (hw (b :: c :: w) (by simp) c (by simp))).1]; simp
    rw [minus, if_pos hi, t]
    by_cases q : w = [45]
    · simp [q]
    · rw [decide_eq_false q]; simp only [Bool.false_eq_true, if_false]; rw [ih n k2 (fun u hu => hw u (by simp [hu])) (by simpa using hn)]; simp [Ne.symm q]
end Call
