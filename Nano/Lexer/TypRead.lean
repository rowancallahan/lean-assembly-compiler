/- Nano/Lexer/TypRead: reading a name and `x :=` in the text (`t213` against `TypSpec.fldEq`). -/
import Nano.Lexer.TypDone
import Nano.Lexer.CmpSound
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem lt_of_ne {i : UInt64} (h : bget t i ≠ 0) : i.toNat < t.length := by
  rcases Nat.lt_or_ge i.toNat t.length with h' | h'
  · exact h'
  · rw [BufL.bget_eq_getD, getD_none h'] at h; exact absurd rfl h
theorem Txt.zero (ht : Txt t) : bget t 0 = 0 := ht.2.2

/-- a name at `i` -/
theorem name_ok (ht : Txt t) {i : UInt64} (h14 : bget t i = 14) :
    (t0 t i = 0 ∧ name (t.drop i.toNat) = none) ∨
    (t0 t i ≠ 0 ∧ i.toNat + 1 < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧ (i + 1).toNat = i.toNat + 1 ∧ ∃ m, name (t.drop i.toNat) = some (14 :: m, t.drop (t0 t i).toNat) ∧
      slice t i.toNat (t0 t i).toNat = 14 :: m ∧ identTok (t.drop (i + 1).toNat) = some (m, t.drop (t0 t i).toNat)) := by
  have hi : i.toNat < t.length := lt_of_ne (by rw [h14]; decide)
  have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by have := ht.1; omega)
  have hd := drop_cons' hi
  rw [← BufL.bget_eq_getD, h14] at hd
  by_cases h0 : t0 t i = 0
  · left; refine ⟨h0, ?_⟩
    have := t0_none t i ht.1 hi h0
    simp only [name, this, Option.bind_none]
  · right
    obtain ⟨a1, a2, a3⟩ := t0_sound t i ht.1 hi h0
    have a3' := a3
    rw [hd] at a3
    simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at a3
    obtain ⟨m, r, b1, b2, b3⟩ := a3
    have b1' : identTok (t.drop (i + 1).toNat) = some (m, t.drop (t0 t i).toNat) := by rw [e1, b1, b3]
    refine ⟨h0, ?_, a2, e1, m, ?_, b2.symm, b1'⟩
    · have l := slice_len (t := t) (Nat.le_of_lt a1) a2
      rw [← b2] at l; simp only [List.length_cons] at l
      have : 0 < m.length := List.length_pos_iff.2 (ident_ne b1); omega
    · simp only [name, a3', Option.bind_some, ← b2, List.head?_cons, ite_true]
theorem name_no {i : UInt64} (h14 : bget t i ≠ 14) : name (t.drop i.toNat) = none := by
  rcases Nat.lt_or_ge i.toNat t.length with h' | h'
  · rw [drop_cons' h', ← BufL.bget_eq_getD]
    generalize bget t i = k at h14
    simp only [name, splitTok]
    split
    · split
      · subst_vars; simp
      · simp
    · simp [h14]
  · rw [List.drop_eq_nil_of_le h']; simp [name, splitTok]
/-- the word at `i` -/
theorem word_at {i : UInt64} {k : UInt64} (h : bget t i = k) (h0 : k ≠ 0) (ht : t.length < 16777216) :
    i.toNat < t.length ∧ (i + 1).toNat = i.toNat + 1 ∧ t.drop i.toNat = k :: t.drop (i + 1).toNat := by
  have hi := lt_of_ne (by rw [h]; exact h0)
  have e : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  exact ⟨hi, e, by rw [drop_cons' hi, ← BufL.bget_eq_getD, h, e]⟩
theorem word_no {i : UInt64} {k : UInt64} {r : W} (h : bget t i ≠ k) : t.drop i.toNat ≠ k :: r := by
  intro e
  rcases Nat.lt_or_ge i.toNat t.length with h' | h'
  · rw [drop_cons' h', ← BufL.bget_eq_getD] at e; injection e with e; exact h e
  · rw [List.drop_eq_nil_of_le h'] at e; cases e

theorem Rows.names {l a b} (H : Rows (FldR t ss P) u a b l) : ∀ f ∈ l, ∃ x, Nm t x f.name := by
  induction H with
  | nil => simp
  | cons h1 h2 _ ih => intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact ⟨_, h2.2.1⟩; exact ih f hf
/-- the row of the field `k` -/
theorem Rows.at {α} {R : α → UInt64 → UInt64 → Prop} (hu : u.length < 33554432) : ∀ {l : List α} {a b : UInt64} {k : Nat} {f : α}, Rows R u a b l → l[k]? = some f →
    ∀ v : UInt64, v.toNat = a.toNat + 2 * k → ∃ x q, At u v.toNat [x, q] ∧ R f x q ∧ Rows R u (v + 2) b (l.drop (k + 1))
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | g :: l, a, b, k, f, H, h, v, hv => by
    cases H with | cons h1 h2 h3 =>
    cases k with
    | zero =>
      have : v = a := UInt64.toNat_inj.1 (by omega)
      subst this; simp at h; subst h; exact ⟨_, _, h1, h2, h3⟩
    | succ k =>
      have := h1.lt; simp only [List.length_cons, List.length_nil] at this
      exact Rows.at hu h3 (by simpa using h) v (by rw [toU (by simp; omega)]; simp; omega)

/-- **`x :=`** at `i`, where a field of the type `c` must come -/
theorem t213_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {cp i : UInt64} (hc : TyR P c cp) :
    match fldEq ss c (t.drop i.toNat) with
    | none => t213 t u cp i = 0
    | some (k, f, r) => (flds ss c)[k]? = some f ∧ t213 t u cp i ≠ 0 ∧ (t213 t u cp i).toNat = (bget u (cp + 4)).toNat + 2 * k ∧
        CurF t ss P u c k cp (t213 t u cp i) ∧ r = t.drop (t0 t i + 1).toNat ∧ (t0 t i + 1).toNat ≤ t.length ∧ i.toNat < (t0 t i).toNat ∧ (t0 t i + 1).toNat = (t0 t i).toNat + 1 := by
  by_cases h14 : bget t i = 14
  · rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, h1, h2, h3, m, hn, hsl, hm⟩
    · simp only [fldEq, hn, Option.bind_none, t213, h14, h0, ht.zero]; rfl
    · by_cases h9 : bget t (t0 t i) = 9
      · obtain ⟨w1, w2, w3⟩ := word_at h9 (by decide) ht.1
        have T := t201_ok ht.1 16777216 (i + 1) m _ (by have := ht.1; omega) hm
        have e : fldEq ss c (t.drop i.toNat) = (fld ss c (14 :: m)).map fun (i', f) => (i', f, t.drop (t0 t i + 1).toNat) := by
          simp only [fldEq, hn, Option.bind_some]; rw [w3]; rfl
        rw [e]
        simp only [t213, h14, h9, beq_self_eq_true, ite_true, T]
        by_cases hp : (pieces m).length = 1
        · have F := fld_ok ht.1 hu Wd (i := i + 1) (by omega) hm (pieces_one hm hp) hc
          simp only at F
          simp only [hp, ite_true, beq_self_eq_true]
          cases ef : fld ss c (14 :: m) with
          | none => rw [ef] at F; simpa using F
          | some kf =>
            obtain ⟨k, f⟩ := kf
            rw [ef] at F; simp only at F; obtain ⟨x, q, F1, F2, F3, F4, F5, F6⟩ := F
            simp only [Option.map_some]
            obtain ⟨q', x', k', a, b, a0, a1, a2, a3, r1, ha, r2, -⟩ := hc.trow Wd
            have r4 := r1.rd hu 4 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r4
            obtain ⟨y, w, g1, g2, g3⟩ := r2.at hu F1 _ (by rw [F3, r4])
            exact ⟨F1, F2, F3, ⟨hc, q', x', k', cp, a, b, f, y, w, At.left (b := [a0, a1, a2, a3]) r1, F1, by rw [F3, r4], g1, g2.2.2.1, g3⟩,
              trivial, by omega, by omega, w2⟩
        · have : fld ss c (14 :: m) = none := by
            rw [fld_eq]
            have : (flds ss c).findIdx? (fun f => f.name == 14 :: m) = none := by
              rw [List.findIdx?_eq_none_iff]
              intro f hf
              obtain ⟨q', x', k', a, b, a0, a1, a2, a3, r1, ha, r2, -⟩ := hc.trow Wd
              obtain ⟨x, m', r', e1, e2, e3⟩ := r2.names f hf
              rw [beq_eq_false_iff_ne]; intro e4; rw [e4] at e1 e3; injection e1 with _ e1; subst e1; rw [e3] at hp; exact hp rfl
            rw [this]; rfl
          simp [this, hp]
      · have e : fldEq ss c (t.drop i.toNat) = none := by
          simp only [fldEq, hn, Option.bind_some]
          split
          · rename_i r2 e; exact absurd e (word_no h9)
          · rfl
        rw [e]; simp [t213, h9]
  · simp [fldEq, name_no h14, t213, h14]
end TypSound
