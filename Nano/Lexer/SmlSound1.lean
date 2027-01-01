/- Nano/Lexer/SmlSound1: the code of the small forms (Nano/Lexer/Sml.lean) against `SmlSpec`, part 1: `@&`. -/
import Nano.Lexer.Sml
import Nano.Lexer.TokAt
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-- `amp` with the token in front: `k`, it is `:` or `→` -/
def ampK (k : Bool) : List W → Option (List W)
  | [] => some []
  | a :: r => if a = [67] then (if k then ampK false r else none) else (ampK (a = [8] || a = [17]) r).map (a :: ·)

theorem ampK_eq : ∀ L : List W, ampK false L = amp L
  | [] => rfl
  | [a] => by by_cases h : a = [67] <;> simp [ampK, amp, h]
  | a :: b :: r => by
    have h1 := ampK_eq (b :: r); have h2 := ampK_eq r
    by_cases h : a = [67]
    · subst h; simp [ampK, amp]
    · by_cases h' : b = [67]
      · subst h'
        by_cases h8 : a = [8] ∨ a = [17]
        · have e : (decide (a = [8]) || decide (a = [17])) = true := by simpa using h8
          simp only [ampK, amp, h, h8, e, ite_false, ite_true, h2]
        · have e : (decide (a = [8]) || decide (a = [17])) = false := by simpa using h8
          simp only [ampK, amp, h, h8, e, ite_false, ite_true]; rfl
      · have e : amp (a :: b :: r) = (amp (b :: r)).map (a :: ·) := by
          rw [amp.eq_def]; split <;> simp_all
        rw [e, ← h1]; simp only [ampK, h, h', ite_false]

theorem ampK_tks : ∀ (L R : List W) (k : Bool), ampK k L = some R → Tks L → Tks R
  | [], R, _, h, _ => by cases h; exact tks_nil
  | a :: L, R, k, h, hL => by
    obtain ⟨h1, h2⟩ := tks_cons.1 hL
    simp only [ampK] at h
    split at h
    · split at h
      · exact ampK_tks L R _ h h2
      · cases h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨R', h3, rfl⟩ := h; exact tks_cons.2 ⟨h1, ampK_tks L R' _ h3 h2⟩

theorem t500_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L : List W) (i k : UInt64) (o : Buf), TokIn t e i L → t500 n t e i k o ≠ [] →
    ∃ R, ampK (k == 1) L = some R ∧ t500 n t e i k o = o ++ R.flatten
  | 0, _, _, _, _, _, h => absurd rfl h
  | n + 1, [], i, k, o, hL, h => by
    have hL : i = e := hL
    subst hL
    have e : t500 (n + 1) t i i k o = o := by rw [t500, ite_eq_right (UInt64.lt_irrefl i)]
    exact ⟨[], rfl, by rw [e]; simp⟩
  | n + 1, a :: L, i, k, o, hL, h => by
    obtain ⟨hl, h1, h3, h2, h4⟩ := id hL
    have e67 := hL.one T 67 (by decide) (by decide)
    have e8 := hL.one T 8 (by decide) (by decide)
    have e17 := hL.one T 17 (by decide) (by decide)
    rw [t500, ite_eq_left hL.lt] at h ⊢
    dsimp only at h ⊢
    by_cases c : bget t i = 67
    · rw [ite_eq_left (bT c)] at h ⊢
      simp only [ampK, e67.2 c, ite_true]
      by_cases hk : (k == 1) = true
      · rw [ite_eq_left hk] at h ⊢; rw [ite_eq_left hk]; exact t500_sound T n L _ 0 o h4 h
      · rw [ite_eq_right hk] at h; exact absurd rfl h
    · rw [ite_eq_right (by simpa using c)] at h ⊢
      obtain ⟨R, r1, r2⟩ := t500_sound T n L _ _ _ h4 h
      refine ⟨a :: R, ?_, ?_⟩
      · simp only [ampK, mt e67.1 c, ite_false]
        have : ((if bget t i == 8 then (1 : UInt64) else if bget t i == 17 then 1 else 0) == 1) = (decide (a = [8]) || decide (a = [17])) := by
          simp only [e8, e17]; by_cases x : bget t i = 8 <;> by_cases y : bget t i = 17 <;> simp [x, y]
        rw [← this, r1]; rfl
      · rw [r2, t6_eq _ t i _ o T h3 (by omega) (by omega), ← h2]; simp

/-! ### the part up to a token outside parentheses -/
theorem upTo_app (ks : List W) : ∀ (L : List W) (d : Nat), L = (upTo ks L d).1 ++ (upTo ks L d).2
  | [], _ => rfl
  | a :: L, d => by
    simp only [upTo]; split
    · rfl
    · simp only [List.cons_append]; exact congrArg (a :: ·) (upTo_app ks L _)

/-- the depth behind a token -/
def dep (a : W) (d : Nat) : Nat := if a = [6] ∨ a = [30] then d + 1 else if a = [7] ∨ a = [31] then d - 1 else d
theorem t502_eq (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) {d : UInt64} (hd : d.toNat < 16777216) : (t502 (bget t i) d).toNat = dep a d.toNat := by
  have e6 := h.one T 6 (by decide) (by decide); have e30 := h.one T 30 (by decide) (by decide)
  have e7 := h.one T 7 (by decide) (by decide); have e31 := h.one T 31 (by decide) (by decide)
  have up : (d + 1).toNat = d.toNat + 1 := add1 hd
  have dn : (if d == 0 then (0 : UInt64) else d - 1).toNat = d.toNat - 1 := by
    by_cases z : d = 0
    · subst z; rfl
    · have : 1 ≤ d.toNat := by rcases Nat.eq_zero_or_pos d.toNat with h | h; exact absurd (UInt64.toNat_inj.1 h) z; exact h
      rw [ite_eq_right (by simpa using z), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using this))]; rfl
  unfold t502 dep k1
  simp only [e6, e30, e7, e31, beq_iff_eq] at dn ⊢
  by_cases c6 : bget t i = 6
  · simp [c6, up]
  by_cases c30 : bget t i = 30
  · simp [c30, up]
  by_cases c7 : bget t i = 7
  · simp only [c7, ite_true, true_or]; simpa using dn
  by_cases c31 : bget t i = 31
  · simp only [c31, ite_true, or_true]; simpa using dn
  simp [c6, c30, c7, c31]
theorem dep_le (a : W) (d : Nat) : dep a d ≤ d + 1 := by
  unfold dep; split
  · omega
  · split <;> omega

theorem t501_sound (T : t.length < 16777216) {e c1 c2 : UInt64} (h1 : c1 ≠ 5 ∧ c1 ≠ 14) (h2 : c2 ≠ 5 ∧ c2 ≠ 14) {ks : List W} (hk : ∀ a : W, (ks.contains a = true ∨ a = [7]) ↔ (a = [c1] ∨ a = [c2] ∨ a = [7])) :
    ∀ (n : Nat) (L : List W) (i d : UInt64), TokIn t e i L → L.length < n → d.toNat + L.length < 16777216 →
    TokIn t (t501 n t e c1 c2 i d) i (upTo ks L d.toNat).1 ∧ TokIn t e (t501 n t e c1 c2 i d) (upTo ks L d.toNat).2
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, [], i, d, hL, _, _ => by
    have hL : i = e := hL
    subst hL
    have : t501 (n + 1) t i c1 c2 i d = i := by rw [t501, ite_eq_right (UInt64.lt_irrefl i)]
    rw [this]; exact ⟨rfl, rfl⟩
  | n + 1, a :: L, i, d, hL, hn, hd => by
    have f1 := hL.one T c1 h1.1 h1.2; have f2 := hL.one T c2 h2.1 h2.2; have f7 := hL.one T 7 (by decide) (by decide)
    simp only [List.length_cons] at hn hd
    have h0 : (d = 0) ↔ (d.toNat = 0) := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
    have hc : ((if d == 0 then (if bget t i == c1 then k1 else if bget t i == c2 then k1 else if bget t i == 7 then 1 else 0) else 0) == 1) = true ↔ (d.toNat = 0 ∧ (ks.contains a = true ∨ a = [7])) := by
      rw [hk, f1, f2, f7, ← h0]
      by_cases x : d = 0 <;> by_cases y : bget t i = c1 <;> by_cases z : bget t i = c2 <;> by_cases w : bget t i = 7 <;> simp [x, y, z, w, k1]
    rw [t501, ite_eq_left hL.lt]
    simp only [upTo]
    by_cases c : d.toNat = 0 ∧ (ks.contains a = true ∨ a = [7])
    · rw [ite_eq_left (hc.2 c), ite_eq_left c]; exact ⟨rfl, hL⟩
    · rw [ite_eq_right (mt hc.1 c), ite_eq_right c]
      have e1 := t502_eq T hL (d := d) (by omega); have e2 := dep_le a d.toNat
      obtain ⟨g1, g2⟩ := t501_sound T h1 h2 hk n L (t0 t i) (t502 (bget t i) d) hL.2.2.2.2 (by omega) (by rw [e1]; omega)
      rw [e1] at g1 g2
      exact ⟨⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, g1⟩, g2⟩
end SmlSpec
