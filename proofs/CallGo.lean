-- SPDX-License-Identifier: GPL-2.0-only
import CallTalk
import CallAbout
/-! # nano/next/call.lean: from one start to the next -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Brain (answer tell who exec want cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- what `out` asks for -/
def what (ph k t n : UInt64) : What := if ph == 9 then .much else if k == 0 then .next else if k == 1 then .file n t else .run t n
theorem what_eq (ph k t n : UInt64) (o : Text) : (what ph k t n).more o = goon ph k t n o := by
  unfold what goon
  cases ph == 9 <;> cases k == 0 <;> cases k == 1 <;> simp only [if_true, if_false, Bool.false_eq_true, What.more]
/-- its state has room -/
structure Fits (s : C) (T : Text) : Prop where
  small : Small s
  words : T.length ≤ 60000
  own : s.e.length ≤ 100000
theorem out_eq {x : List UInt8} {e : UInt64} {T : Text} (hx : Seg x wORDS e T) {s : C} (f : Fits s T) {j M N} (h : Made j M s N) (hj : j ≤ 16) (k t n : UInt64) (hr : k ≠ 0 → k ≠ 1 → n.toNat ≤ 0x100000 ∧ t.toNat < 2 ^ 32) :
    ∃ a : Ask, out x e k t n s = a.bytes ∧ a.st = stateB s T ∧ a.w = what s.ph k t n ∧ a.Good ∧ ∀ i < 0x2000000, a.mem M i = N i := by
  obtain ⟨h1, l, a, b, c, d⟩ := h
  have S : (stateB s T).length ≤ 0xF0000 := by rw [stateB_len]; have := f.words; have := f.own; omega
  refine ⟨⟨l, s.b, stateB s T, what s.ph k t n⟩, ?_, rfl, rfl, ⟨by show l.length ≤ 16; omega, c, S, h1, fun p m q => ?_⟩, fun i hi => d _ (by simp; omega) i hi⟩
  · unfold out; dsimp only
    rw [state_eq hx s (by have := f.own; omega), Script.app_all _ _ (by omega), Ask.bytes, what_eq, a]
  · unfold what at q; split at q; simp at q; split at q; simp at q; split at q; simp at q
    rename_i a1 a2 a3; simp only [What.run.injEq] at q; rw [← q.2, ← q.1]; exact hr (by simpa using a2) (by simpa using a3)
/-- only the memory below counts -/
theorem hears_congr {D P w M N ev see M' g} (h : Hears D P w M ev see M' g) (e : ∀ i < 0x2000000, M i = N i) (hr : ∀ p n, w = .run p n → n.toNat ≤ 0x100000) : Hears D P w N ev see M' g := by
  have K : ∀ {t n}, Kept t n M M' → Kept t n N M' := fun k i a b c => by rw [k i a b c]; exact e i (by omega)
  have S : ∀ n : UInt64, n.toNat ≤ 254 → slice M pTH.toNat n.toNat = slice N pTH.toNat n.toNat := fun n hn => slice_ext fun i hi => e _ (by show 0x1310000 + i < _; omega)
  cases h with
  | next b n k h => exact .next b n (K k) h
  | file a b c d e' => exact .file (by rw [← S _ b]; exact a) b c (K d) e'
  | nofile b k h1 h2 h3 h4 => exact .nofile b k h1 (by rw [← S _ h1]; exact h2) (K h3) h4
  | longname b k h1 h2 h3 => exact .longname b k h1 (K h2) h3
  | bigfile b k h1 h2 h3 h4 h5 => exact .bigfile b k (by rw [← S _ h2]; exact h1) h2 h3 (K h4) h5
  | gone b k h1 h2 h3 => exact .gone b k h1 (K h2) h3
  | @ran _ _ p n o h1 h2 h3 h4 => 
    have := hr _ _ rfl
    exact .ran (by rw [← slice_ext (w := M) (a := 0) (a' := 0) fun i hi => e _ (by omega)]; exact h1) h2 (K h3) h4
  | @failed _ _ p n b k h1 h2 h3 =>
    have := hr _ _ rfl
    exact .failed b k (by rw [← slice_ext (w := M) (a := 0) (a' := 0) fun i hi => e _ (by omega)]; exact h1) (K h2) h3
/-- an event is never 5, and its number is small -/
theorem hears_event {D P w M ev see M' g} (h : Hears D P w M ev see M' g) : ∃ k b n, ev = eventB k b n ∧ k ≠ 5 ∧ n < 2 ^ 32 ∧ see.length ≤ 64 := by
  cases h
  case next => exact ⟨_, _, _, rfl, by decide, by assumption, by simp⟩
  case file => exact ⟨_, _, _, rfl, by decide, by omega, by simp; omega⟩
  case ran => exact ⟨_, _, _, rfl, by decide, by omega, by simp; omega⟩
  all_goals exact ⟨_, _, _, rfl, by decide, by assumption, by simp⟩
/-- **if `call` answers so, it goes on**: it is started again with its own state and what came -/
theorem go_on {D P T R g x M} {e : UInt64} (hx : Seg x wORDS e T) {s : C} (f : Fits s T) {j N} (h : Made j M s N) (hj : j ≤ 16) {k t n : UInt64} (hr : k ≠ 0 → k ≠ 1 → n.toNat ≤ 0x100000 ∧ t.toNat < 2 ^ 32) (ht : k = 1 → t.toNat < 2 ^ 32) (own : k ≠ 0 → k ≠ 1 → Own T t.toNat)
    (hm : m x = out x e k t n s) (h9 : s.ph ≠ 9)
    (go : ∀ k' b n' z M' g', Hears D P (what s.ph k t n) N (eventB k' b n') z M' g' → n' < 2 ^ 32 → ∀ x' e', Seg x' wORDS e' T → Seg x' (e' + l4 x' 60) (len x') z →
      m x' = event x' e' k'.toUInt64 (UInt64.ofNat n') b.toUInt64 s.ph (about x' (wORDS + s.a) e') (pay (cost s.ph k'.toUInt64 (UInt64.ofNat n') s.ni) s.bare) → Goes D P T R (g || g') x' M') : Goes D P T R g x M := by
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := out_eq hx f h hj k t n hr
  have hw : ∀ {q}, what s.ph k t n = q → q ≠ .much := fun q => by
    rw [← q]; unfold what; rw [if_neg (by simpa using h9)]; split; simp; split <;> simp
  refine .step a (hm.trans a1) (by rw [a3]; exact hw rfl) a4 (fun p m q => ?_) (hears_some _ _ _ _ (by rw [a3]; exact hw rfl) fun n' t' q => ?_) fun ev see M' g' he => ?_
  · rw [a3] at q; unfold what at q; rw [if_neg (by simpa using h9)] at q; split at q; simp at q; split at q; simp at q
    rename_i q1 q2; simp only [What.run.injEq] at q; rw [← q.1]; exact own (by simpa using q1) (by simpa using q2)
  · rw [a3] at q; unfold what at q; rw [if_neg (by simpa using h9)] at q; split at q; simp at q; split at q
    · rename_i q1; simp only [What.file.injEq] at q; rw [← q.2]; exact ht (by simpa using q1)
    · simp at q
  · rw [a3] at he
    have he := hears_congr he a5 fun p n' q => (a4.run p n' (by rw [a3]; exact q)).1
    obtain ⟨k', b, n', rfl, h5, hn, hz⟩ := hears_event he
    have B : (eventB k' b n' ++ (stateB s T ++ see)).length < 2 ^ 32 := by
      have := f.words; have := f.own; have := stateB_len s T; simp only [List.length_append, eventB, Script.le4, List.length_cons, List.length_nil]; omega
    obtain ⟨e', c1, c2, c3, -⟩ := load_eq f.small h5 hn B
    rw [a2]; exact go k' b n' see M' g' he hn _ e' c2 c3 c1
/-- it was too much -/
theorem too_much {D P T R g x M} {e : UInt64} (hx : Seg x wORDS e T) {s : C} (f : Fits s T) {j N} (h : Made j M s N) (hj : j ≤ 16) {k t n : UInt64} (hr : k ≠ 0 → k ≠ 1 → n.toNat ≤ 0x100000 ∧ t.toNat < 2 ^ 32)
    (hm : m x = out x e k t n s) (h9 : s.ph = 9) (r : R g .much) : Goes D P T R g x M := by
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := out_eq hx f h hj k t n hr
  exact .much a (hm.trans a1) (by rw [a3, h9]; rfl) a4 r
end Call
