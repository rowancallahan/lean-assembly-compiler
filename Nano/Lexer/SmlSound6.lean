/- Nano/Lexer/SmlSound6: the code of the small forms (Nano/Lexer/Sml4.lean) against `SmlSpec`, part 6: what the buffer `w` holds: words, the table of the pairs, and the names of the structures. -/
import Nano.Lexer.Sml4
import Nano.Lexer.SmlSound5
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t w : Buf}

/-! ### parts of a buffer that only grows -/
def Rg (w : Buf) (a b : UInt64) (X : W) : Prop := a.toNat ≤ b.toNat ∧ b.toNat ≤ w.length ∧ slice w a.toNat b.toNat = X
theorem slice_old {w X : Buf} {a b : Nat} (h : b ≤ w.length) : slice (w ++ X) a b = slice w a b := by
  unfold slice
  by_cases c : a ≤ w.length
  · rw [List.drop_append_of_le_length c, List.take_append_of_le_length (by simp; omega)]
  · rw [show b - a = 0 by omega]; simp
theorem Rg.app {a b : UInt64} {X : W} (h : Rg w a b X) (Y : Buf) : Rg (w ++ Y) a b X := ⟨h.1, by rw [List.length_append]; have := h.2.1; omega, by rw [slice_old h.2.1]; exact h.2.2⟩
theorem szN (h : w.length < 2 ^ 63) : (bsize w).toNat = w.length := by simp only [bsize]; simp; omega
theorem szA (h : w.length < 2 ^ 62) {k : UInt64} (hk : k.toNat < 1000) : (bsize w + k).toNat = w.length + k.toNat := by rw [UInt64.toNat_add, szN (by omega)]; omega
/-- what stands from `w.length` on -/
theorem slice_new {w Y : Buf} {b : Nat} (hb : b = w.length + Y.length) : slice (w ++ Y) w.length b = Y := by subst hb; unfold slice; simp
theorem bget_at {w Y : Buf} {k : UInt64} {j : Nat} (h : k.toNat = w.length + j) : bget (w ++ Y) k = Y.getD j 0 := by
  rw [BufL.bget_eq_getD, h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]; congr 2; omega

theorem t529_eq : ∀ (n : Nat) (a b : UInt64) (w : Buf), b.toNat ≤ w.length → a.toNat ≤ b.toNat → b.toNat - a.toNat < n → t529 n a b w = w ++ slice w a.toNat b.toNat
  | 0, _, _, _, _, _, h => by omega
  | n + 1, a, b, w, hb, hab, hn => by
    rw [t529]
    by_cases c : a < b
    · have c' := UInt64.lt_iff_toNat_lt.1 c
      have a1 : (a + 1).toNat = a.toNat + 1 := by have := b.toNat_lt; rw [UInt64.toNat_add]; simp; omega
      rw [ite_eq_left c]; dsimp only
      have e : t26 w (bget w a) = w ++ [bget w a] := rfl
      rw [e, t529_eq n (a + 1) b _ (by simp; omega) (by omega) (by omega), slice_old hb, a1, List.append_assoc]; congr 1
      rw [show slice w a.toNat b.toNat = (bget w a) :: slice w (a.toNat + 1) b.toNat from ?_]; rfl
      unfold slice
      rw [BufL.bget_eq_getD, List.drop_eq_getElem_cons (by omega), show b.toNat - a.toNat = (b.toNat - (a.toNat + 1)) + 1 by omega, List.take_succ_cons]
      congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · have c' : a.toNat = b.toNat := by have := mt UInt64.lt_iff_toNat_lt.2 c; omega
      rw [ite_eq_right c, c']; simp [slice]

/-! ### words of whole tokens -/
theorem flat_inj {A B : List W} (hA : Tks A) (hB : Tks B) (h : A.flatten = B.flatten) : A = B := by
  have h1 := toks_flat A (A.length + B.length + 1) hA (by omega)
  have h2 := toks_flat B (A.length + B.length + 1) hB (by omega)
  rw [h, h2] at h1; exact (Option.some.inj h1).symm
theorem tk_op : TkW OP := fun r => by simp [OP, splitTok, identTok]

/-! ### the names of the structures -/
theorem t526_eq : ∀ (n : Nat) (j : UInt64) (o : Buf), j.toNat < n → t526 n j o = o ++ (List.replicate j.toNat [1, 112]).flatten
  | 0, _, _, h => by omega
  | n + 1, j, o, h => by
    rw [t526]
    by_cases c : j = 0
    · subst c; simp
    · have j0 : j.toNat ≠ 0 := fun h => c (UInt64.toNat_inj.1 h)
      have j1 : (j - 1).toNat = j.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
      rw [ite_eq_right (by simpa using c), t526_eq n (j - 1) _ (by omega), j1]
      obtain ⟨m, e⟩ : ∃ m, j.toNat = m + 1 := ⟨j.toNat - 1, by omega⟩
      rw [e, List.replicate_succ]; simp [t26, bpush]
theorem t527_eq {j : UInt64} {k : Nat} (h : j.toNat = k + 1) (hk : k < 16777000) (o : Buf) : t527 j o = o ++ tn k := by
  unfold t527; rw [t526_eq _ _ _ (by omega), h]; simp [t26, bpush, tn, T0]
theorem tn_len (k : Nat) : (tn k).length = 2 * k + 6 := by
  have : ∀ m, (List.replicate m ([1, 112] : W)).flatten.length = 2 * m := by intro m; induction m with | zero => rfl | succ m ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega
  unfold tn; rw [List.length_append, List.length_append, this]; simp [T0]; omega
theorem tk_tn (k : Nat) : TkW (tn k) := by
  have : ∀ m r, identTok ((List.replicate m ([1, 112] : W)).flatten ++ 0 :: r) = some ((List.replicate m ([1, 112] : W)).flatten ++ [0], r) := by
    intro m r; induction m with
    | zero => simp [identTok]
    | succ m ih => rw [List.replicate_succ]; simp only [List.flatten_cons, List.cons_append, List.nil_append, identTok, ih]; rfl
  intro r
  have e : tn k ++ r = 14 :: 1 :: 37 :: ((List.replicate (k + 1) ([1, 112] : W)).flatten ++ 0 :: r) := by simp [tn, T0]
  rw [e]; simp [splitTok, identTok, this, tn, T0]

/-! ### the table, the last pair first -/
def RT (w : Buf) : UInt64 → Tab → Prop
  | h, [] => h = 0
  | h, (A, B) :: T => h ≠ 0 ∧ (h.toNat + 6 ≤ w.length ∧ 6 * (T.length + 1) ≤ w.length) ∧ (bget w (h + 1)).toNat = T.length + 1 ∧ Rg w (bget w (h + 2)) (bget w (h + 3)) A.flatten ∧ Rg w (bget w (h + 4)) (bget w (h + 5)) B.flatten ∧
      Tks A ∧ Tks B ∧ (A, B) ∉ T ∧ RT w (bget w h) T
theorem addk {h k : UInt64} {n : Nat} (h1 : h.toNat + 6 ≤ n) (hn : n < 2 ^ 63) (hk : k.toNat < 6) : (h + k).toNat = h.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
theorem RT.app (Y : Buf) (L : w.length < 2 ^ 63) : ∀ {T : Tab} {h : UInt64}, RT w h T → RT (w ++ Y) h T
  | [], _, h => h
  | (A, B) :: T, h, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
    obtain ⟨h1, hz⟩ := h1
    have g : ∀ k : UInt64, k.toNat < 6 → bget (w ++ Y) (h + k) = bget w (h + k) := fun k hk => bget_app (by rw [addk h1 L hk]; omega)
    have g0 : bget (w ++ Y) h = bget w h := bget_app (by omega)
    refine ⟨h0, ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega⟩, ?_, ?_, ?_, h5, h6, h7, ?_⟩
    · rw [g 1 (by decide)]; exact h2
    · rw [g 2 (by decide), g 3 (by decide)]; exact h3.app Y
    · rw [g 4 (by decide), g 5 (by decide)]; exact h4.app Y
    · rw [g0]; exact h8.app Y L
theorem RT.len {T : Tab} {h : UInt64} (r : RT w h T) : 6 * T.length ≤ w.length := by
  cases T with
  | nil => simp
  | cons p T => exact r.2.1.2
theorem RT.num {T : Tab} {h : UInt64} (r : RT w h T) : (if h == 0 then 0 else bget w (h + 1)).toNat = T.length := by
  cases T with
  | nil => have r : h = 0 := r; subst r; rfl
  | cons p T => obtain ⟨h0, -, h2, -⟩ := r; rw [ite_eq_right (by simpa using h0), h2]; rfl

theorem same2 (T : w.length < 16777216) {a b c d : UInt64} {X Y : W} (h1 : Rg w a b X) (h2 : Rg w c d Y) : (t150 w a b c d == 1) = true ↔ X = Y := by
  rw [beq_iff_eq, t150_eq w a b c d T h1.1 h1.2.1 h2.1 h2.2.1, h1.2.2, h2.2.2]

theorem t525_sound (L : w.length < 16777216) {A B : List W} {a b c d : UInt64} (hA : Tks A) (hB : Tks B) (ra : Rg w a b A.flatten) (rb : Rg w c d B.flatten) : ∀ (T : Tab) (n : Nat) (h : UInt64), RT w h T → T.length < n →
    match T.reverse.findIdx? (· == (A, B)) with | some k => (t525 n w h a b c d).toNat = k + 1 ∧ k < T.length | none => t525 n w h a b c d = 0
  | _, 0, _, _, h => by omega
  | [], n + 1, h, r, _ => by have r : h = 0 := r; subst r; rw [t525, ite_eq_left (by rfl)]; rfl
  | (A', B') :: T, n + 1, h, r, hn => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := r
    have ih := t525_sound L hA hB ra rb T n _ h8 (by simp at hn; omega)
    rw [t525, ite_eq_right (by simpa using h0)]
    have s1 := same2 L h3 ra; have s2 := same2 L h4 rb
    rw [List.reverse_cons, List.findIdx?_append]
    by_cases pq : (A', B') = (A, B)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj pq
      rw [ite_eq_left (s1.2 rfl), ite_eq_left (s2.2 rfl)]
      have : T.reverse.findIdx? (· == (A', B')) = none := by
        rw [List.findIdx?_eq_none_iff]; intro x hx; simp only [beq_eq_false_iff_ne]; rintro rfl; exact h7 (List.mem_reverse.1 hx)
      rw [this]; simp [h2]
    · have pq' : ¬ ((if t150 w (bget w (h + 2)) (bget w (h + 3)) a b == 1 then t150 w (bget w (h + 4)) (bget w (h + 5)) c d else 0) == 1) = true := by
        by_cases x : (t150 w (bget w (h + 2)) (bget w (h + 3)) a b == 1) = true
        · rw [ite_eq_left x, s2]; intro y; exact pq (by rw [flat_inj h5 hA (s1.1 x), flat_inj h6 hB y])
        · rw [ite_eq_right x]; decide
      rw [ite_eq_right pq']
      have : ([(A', B')] : Tab).findIdx? (· == (A, B)) = none := by simp only [List.findIdx?_cons, List.findIdx?_nil]; rw [show ((A', B') == (A, B)) = false by simpa using pq]; rfl
      rw [this]
      cases hx : T.reverse.findIdx? (· == (A, B)) with
      | none => rw [hx] at ih; exact ih
      | some k => rw [hx] at ih; simp only [Option.some_or]; exact ⟨ih.1, by simp; omega⟩
end SmlSpec
