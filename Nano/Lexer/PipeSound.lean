/- Nano/Lexer/PipeSound: the pipeline pass `C.t30` (Nano/Lexer/Dsg.lean) meets its specification `PipeSpec.pipe`
(Nano/Lexer/PipeSpec.lean): `t30_sound : C.t30 t ≠ [] → PipeSpec.pipe t = some (C.t30 t)`, and with it `t50_sound` (frame, definition forms, pipe, conditions, match: `DsSpec.dsM`).  The pass keeps the output of
all open parenthesis levels in one buffer (`flat`), the level being read last; `Stk` is how the levels around it are
saved. -/
import Nano.Lexer.CmpSound
import Nano.Lexer.FunSound
namespace PipeSpec
open C DsSpec

/-! ### numbers -/

theorem bsz {o : Buf} (h : o.length < 2 ^ 32) : (bsize o).toNat = o.length := by simp [bsize]; omega

theorem ltsz {o : Buf} {p : UInt64} (h : o.length < 2 ^ 32) : p < bsize o ↔ p.toNat < o.length := by
  rw [UInt64.lt_iff_toNat_lt, bsz h]

theorem addN {p k : UInt64} (h : p.toNat + k.toNat < 2 ^ 64) : (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add]; omega

theorem subN {p k : UInt64} (h : k.toNat ≤ p.toNat) : (p - k).toNat = p.toNat - k.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)

theorem tn0 (q : UInt64) : (q.toNat = 0) = (q = 0) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn1 (q : UInt64) : (q.toNat = 1) = (q = 1) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn2 (q : UInt64) : (q.toNat = 2) = (q = 2) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn3 (q : UInt64) : (q.toNat = 3) = (q = 3) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn4 (q : UInt64) : (q.toNat = 4) = (q = 4) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn5 (q : UInt64) : (q.toNat = 5) = (q = 5) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn6 (q : UInt64) : (q.toNat = 6) = (q = 6) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩
theorem tn7 (q : UInt64) : (q.toNat = 7) = (q = 7) := propext ⟨fun h => UInt64.toNat_inj.1 h, fun h => by rw [h]; rfl⟩

/-! ### the reversal in place (t32) and the move of a `|>`'s function part (t33) -/

theorem getD_mid (P : List UInt64) (x : UInt64) (R : List UInt64) : (P ++ x :: R).getD P.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem set_mid (P : List UInt64) (x y : UInt64) (R : List UInt64) : (P ++ x :: R).set P.length y = P ++ y :: R := by
  induction P with
  | nil => rfl
  | cons a P ih => simp [ih]

theorem t32_eq : ∀ (n : Nat) (P M S : List UInt64) (a b : UInt64), (P ++ M ++ S).length < 2 ^ 32 → a.toNat = P.length →
    b.toNat = P.length + M.length → M.length ≤ 2 * n → t32 n (P ++ M ++ S) a b = P ++ M.reverse ++ S
  | 0, P, M, S, a, b, _, _, _, hn => by
    have : M = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [t32]
  | n + 1, P, M, S, a, b, hl, ha, hb, hn => by
    simp only [t32]
    have a1 : (a + 1).toNat = a.toNat + 1 := addN (by simp at hl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    by_cases hlt : a + 1 < b
    · have hlt' : a.toNat + 1 < b.toNat := by rw [← a1]; exact UInt64.lt_iff_toNat_lt.1 hlt
      rw [ite_eq_left hlt]
      obtain ⟨x, M1, rfl⟩ : ∃ x M1, M = x :: M1 := by
        cases M with
        | nil => simp at hb; omega
        | cons x M1 => exact ⟨x, M1, rfl⟩
      have hM1 : M1 ≠ [] := by intro e; subst e; simp at hb; omega
      obtain ⟨M2, y, rfl⟩ : ∃ M2 y, M1 = M2 ++ [y] := ⟨M1.dropLast, M1.getLast hM1, (List.dropLast_concat_getLast hM1).symm⟩
      have b1 : (b - 1).toNat = P.length + 1 + M2.length := by
        rw [subN (by have : (1 : UInt64).toNat = 1 := rfl; omega)]
        have : (1 : UInt64).toNat = 1 := rfl
        simp at hb; omega
      have e0 : P ++ x :: (M2 ++ [y]) ++ S = P ++ x :: (M2 ++ y :: S) := by simp
      have gx : bget (P ++ x :: (M2 ++ [y]) ++ S) a = x := by
        rw [BufL.bget_eq_getD, ha, e0, getD_mid]
      have e1 : P ++ x :: (M2 ++ y :: S) = (P ++ x :: M2) ++ y :: S := by simp
      have gy : bget (P ++ x :: (M2 ++ [y]) ++ S) (b - 1) = y := by
        rw [BufL.bget_eq_getD, b1, e0, e1, show P.length + 1 + M2.length = (P ++ x :: M2).length by simp; omega, getD_mid]
      rw [gx, gy]
      have s1 : bset (P ++ x :: (M2 ++ [y]) ++ S) a y = (P ++ y :: M2) ++ y :: S := by
        simp only [bset]; rw [ha, e0, set_mid]; simp
      have s2 : bset ((P ++ y :: M2) ++ y :: S) (b - 1) x = (P ++ [y]) ++ M2 ++ (x :: S) := by
        simp only [bset]; rw [b1, show P.length + 1 + M2.length = (P ++ y :: M2).length by simp; omega, set_mid]; simp
      rw [s1, s2, t32_eq n (P ++ [y]) M2 (x :: S) (a + 1) (b - 1) (by simp at hl ⊢; omega) (by rw [a1, ha]; simp)
        (by rw [b1]; simp) (by simp at hn; omega)]
      simp
    · rw [ite_eq_right hlt]
      have hle : b.toNat ≤ a.toNat + 1 := by
        have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hlt); rw [a1] at this; exact this
      have : M.length ≤ 1 := by omega
      have hr : M.reverse = M := by
        match M, this with
        | [], _ => rfl
        | [_], _ => rfl
      rw [hr]

theorem t33_eq (P E G : List UInt64) (b m : UInt64) (hl : (P ++ E ++ G).length ≤ 2 ^ 25) (hb : b.toNat = P.length)
    (hm : m.toNat = P.length + E.length) : t33 (P ++ E ++ G) b m = P ++ G ++ [6] ++ E ++ [7] := by
  have hz : (bsize (P ++ E ++ G) + 1).toNat = P.length + E.length + G.length + 1 := by
    rw [addN (by rw [bsz (by omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega), bsz (by omega)]
    simp; omega
  simp only [List.length_append] at hl
  simp only [t33, bpush]
  have r1 : t32 33554432 (P ++ E ++ G ++ [6]) b m = P ++ E.reverse ++ (G ++ [6]) := by
    have := t32_eq 33554432 P E (G ++ [6]) b m (by simp; omega) hb hm (by omega)
    simpa using this
  have r2 : t32 33554432 (P ++ E.reverse ++ (G ++ [6])) m (bsize (P ++ E ++ G) + 1) =
      P ++ E.reverse ++ (G ++ [6]).reverse := by
    have := t32_eq 33554432 (P ++ E.reverse) (G ++ [6]) [] m (bsize (P ++ E ++ G) + 1) (by simp; omega) (by rw [hm]; simp)
      (by rw [hz]; simp; omega) (by simp; omega)
    simpa using this
  have r3 : t32 33554432 (P ++ E.reverse ++ (G ++ [6]).reverse) b (bsize (P ++ E ++ G) + 1) = P ++ G ++ [6] ++ E := by
    have := t32_eq 33554432 P (E.reverse ++ (G ++ [6]).reverse) [] b (bsize (P ++ E ++ G) + 1) (by simp; omega) hb
      (by rw [hz]; simp; omega) (by simp; omega)
    simpa using this
  rw [r1, r2, r3]

/-! ### a token's class (t31), the states (t35), the end of a term (t37, t38, t36) -/

theorem t31_eq (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (c1 : t0 t i ≠ 0) :
    (t31 t i (t0 t i)).toNat = cls (slice t i.toNat (t0 t i).toNat) := by
  obtain ⟨e1, e2, -⟩ := t0_sound t i ht hl c1
  have hh := slice_head t i.toNat (t0 t i).toNat e1 e2
  have hd : (slice t i.toNat (t0 t i).toNat).headD 0 = bget t i := by
    rw [BufL.bget_eq_getD]
    cases h : slice t i.toNat (t0 t i).toNat with
    | nil => rw [h] at hh; simp at hh
    | cons a r => rw [h] at hh; simp at hh ⊢; exact hh
  unfold t31 cls
  rw [t2_eq t i _ ht e1 e2, t3_eq t i _ ht e1 e2]
  simp only [hd, beq_iff_eq, apply_ite UInt64.toNat, UInt64.reduceToNat]
  by_cases hM : slice t i.toNat (t0 t i).toNat = MATCH <;> by_cases hW : slice t i.toNat (t0 t i).toNat = WITH <;>
    simp [hM, hW]

theorem t35_eq (q : UInt64) : (t35 q).toNat = atomSt q.toNat := by
  unfold t35 atomSt
  simp only [tn0, tn3, beq_iff_eq, apply_ite UInt64.toNat, UInt64.reduceToNat]

/-- the words a level still owes to the output: its `)`s and the `(` `)` of a `|>` -/
def owe (c st : Nat) : Nat := c + (if st = 3 ∨ st = 4 then 2 else 0)

theorem t38_eq : ∀ (n : Nat) (c : UInt64) (o : Buf), c.toNat ≤ n → t38 n c o = o ++ List.replicate c.toNat 7
  | 0, c, o, h => by
    have : c.toNat = 0 := by omega
    simp [t38, this]
  | n + 1, c, o, h => by
    simp only [t38]
    by_cases hc : 0 < c
    · have hc' : 0 < c.toNat := UInt64.lt_iff_toNat_lt.1 hc
      have e1 : (c - 1).toNat = c.toNat - 1 := subN (by have : (1 : UInt64).toNat = 1 := rfl; omega)
      rw [ite_eq_left hc, t38_eq n (c - 1) _ (by omega), e1, bpush]
      obtain ⟨k, hk⟩ : ∃ k, c.toNat = k + 1 := ⟨c.toNat - 1, by omega⟩
      rw [hk]; simp [List.replicate_succ]
    · have : c.toNat = 0 := by
        have := UInt64.le_iff_toNat_le.1 (UInt64.not_lt.1 hc); simpa using this
      rw [ite_eq_right hc, this]; simp

theorem t36_fin (base pre e g : List UInt64) (b m c q : UInt64) (hb : b.toNat = (base ++ pre).length)
    (hm : m.toNat = b.toNat + e.length)
    (hlen : (base ++ pre ++ e ++ g).length + owe c.toNat q.toNat ≤ 2 ^ 25) (h : t37 c q = 1) :
    ∃ x, fin ⟨pre, e, g, c.toNat, q.toNat⟩ = some x ∧ t36 (base ++ pre ++ e ++ g) b m c q = base ++ pre ++ x ∧
      x.length ≤ e.length + g.length + owe c.toNat q.toNat := by
  unfold t37 at h
  unfold fin t36 owe at *
  simp only [tn0, tn1, tn2, tn3, tn4, beq_iff_eq] at h hlen ⊢
  by_cases q4 : q = 4
  · subst q4
    simp only [ite_true] at hlen ⊢
    refine ⟨_, rfl, ?_, by simp; omega⟩
    have := t33_eq (base ++ pre) e g b m (by simp at hlen ⊢; omega) hb (by rw [hm, hb])
    simp only [List.append_assoc] at this ⊢; exact this
  · simp only [q4, ite_false, or_false] at h hlen ⊢
    by_cases q3 : q = 3
    · rw [ite_eq_left q3] at h; cases h
    simp only [q3, ite_false] at h hlen ⊢
    have hc : c = 0 ∨ q = 1 ∨ q = 2 := by
      by_cases c0 : c = 0
      · exact .inl c0
      rw [ite_eq_right c0] at h
      by_cases q1 : q = 1
      · exact .inr (.inl q1)
      rw [ite_eq_right q1] at h
      by_cases q2 : q = 2
      · exact .inr (.inr q2)
      rw [ite_eq_right q2] at h; cases h
    rw [ite_eq_left hc]
    refine ⟨_, rfl, ?_, by simp; omega⟩
    rw [t38_eq _ c _ (by simp at hlen; omega)]; simp

/-! ### the saved levels -/

theorem owe_atom (c st : Nat) : owe c (atomSt st) = owe c st := by
  unfold owe atomSt
  by_cases h0 : st = 0
  · subst h0; simp
  by_cases h3 : st = 3
  · subst h3; simp
  simp [h0, h3]

/-- the output of the levels `ps` (innermost first) -/
def flat : List Fr → List UInt64
  | [] => []
  | r :: ps => flat ps ++ r.pre ++ r.e ++ r.g

/-- what the levels `ps` still owe -/
def owes : List Fr → Nat
  | [] => 0
  | r :: ps => owe r.c r.st + owes ps

/-- the levels around the one being read, as saved in `s`: `p` is the entry (5 words: where the level's term starts in
the output, where the part after its `|>` starts, its `)`s owed, its state, the entry of the level around it) of the
innermost one, 0 for none -/
def Stk (s : Buf) : UInt64 → List Fr → Prop
  | p, [] => p = 0
  | p, r :: ps => p ≠ 0 ∧ p.toNat + 4 < s.length ∧ (bget s p).toNat = (flat ps ++ r.pre).length ∧
      (bget s (p + 1)).toNat = (flat ps ++ r.pre).length + r.e.length ∧ (bget s (p + 2)).toNat = r.c ∧
      (bget s (p + 3)).toNat = r.st ∧ Stk s (bget s (p + 4)) ps

theorem bget_app {s : Buf} (x : List UInt64) {p : UInt64} (h : p.toNat < s.length) : bget (s ++ x) p = bget s p := by
  rw [BufL.bget_eq_getD, BufL.bget_eq_getD, BufL.getD_app_left _ _ _ h]

theorem stk_app {s : Buf} (x : List UInt64) (hs : s.length < 2 ^ 32) : ∀ (ps : List Fr) (p : UInt64), Stk s p ps →
    Stk (s ++ x) p ps
  | [], _, h => h
  | r :: ps, p, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have a1 : (p + 1).toNat = p.toNat + 1 := addN (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    have a2 : (p + 2).toNat = p.toNat + 2 := addN (by have : (2 : UInt64).toNat = 2 := rfl; omega)
    have a3 : (p + 3).toNat = p.toNat + 3 := addN (by have : (3 : UInt64).toNat = 3 := rfl; omega)
    have a4 : (p + 4).toNat = p.toNat + 4 := addN (by have : (4 : UInt64).toNat = 4 := rfl; omega)
    refine ⟨h1, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bget_app x (by omega)]; exact h3
    · rw [bget_app x (by omega)]; exact h4
    · rw [bget_app x (by omega)]; exact h5
    · rw [bget_app x (by omega)]; exact h6
    · rw [bget_app x (by omega)]; exact stk_app x hs ps _ h7

theorem stk_push {s : Buf} {p b m c q : UInt64} {pre e g : List UInt64} {ps : List Fr} (hs : s.length < 2 ^ 32)
    (hs0 : 0 < s.length) (h : Stk s p ps) (hb : b.toNat = (flat ps ++ pre).length) (hm : m.toNat = b.toNat + e.length) :
    Stk (bpush (bpush (bpush (bpush (bpush s b) m) c) q) p) (bsize s) (⟨pre, e, g, c.toNat, q.toNat⟩ :: ps) := by
  have e0 : bpush (bpush (bpush (bpush (bpush s b) m) c) q) p = s ++ [b, m, c, q, p] := by simp [bpush]
  have hz := bsz hs
  have a1 : (bsize s + 1).toNat = s.length + 1 := by rw [addN (by rw [hz]; have : (1 : UInt64).toNat = 1 := rfl; omega), hz]; rfl
  have a2 : (bsize s + 2).toNat = s.length + 2 := by rw [addN (by rw [hz]; have : (2 : UInt64).toNat = 2 := rfl; omega), hz]; rfl
  have a3 : (bsize s + 3).toNat = s.length + 3 := by rw [addN (by rw [hz]; have : (3 : UInt64).toNat = 3 := rfl; omega), hz]; rfl
  have a4 : (bsize s + 4).toNat = s.length + 4 := by rw [addN (by rw [hz]; have : (4 : UInt64).toNat = 4 := rfl; omega), hz]; rfl
  have g0 : bget (s ++ [b, m, c, q, p]) (bsize s) = b := by
    rw [BufL.bget_eq_getD, hz]; exact BufL.getD_app_right s _ 0
  have g1 : bget (s ++ [b, m, c, q, p]) (bsize s + 1) = m := by
    rw [BufL.bget_eq_getD, a1]; exact BufL.getD_app_right s _ 1
  have g2 : bget (s ++ [b, m, c, q, p]) (bsize s + 2) = c := by
    rw [BufL.bget_eq_getD, a2]; exact BufL.getD_app_right s _ 2
  have g3 : bget (s ++ [b, m, c, q, p]) (bsize s + 3) = q := by
    rw [BufL.bget_eq_getD, a3]; exact BufL.getD_app_right s _ 3
  have g4 : bget (s ++ [b, m, c, q, p]) (bsize s + 4) = p := by
    rw [BufL.bget_eq_getD, a4]; exact BufL.getD_app_right s _ 4
  rw [e0]
  refine ⟨?_, by rw [hz]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro e'; rw [e'] at hz; have : (0 : UInt64).toNat = 0 := rfl; omega
  · rw [g0]; exact hb
  · rw [g1, hm, hb]
  · rw [g2]
  · rw [g3]
  · rw [g4]; exact stk_app _ hs ps p h

/-! ### the pass (t34) -/

theorem owes_cons (r : Fr) (ps : List Fr) : owes (r :: ps) = owe r.c r.st + owes ps := rfl
theorem flat_cons (r : Fr) (ps : List Fr) : flat (r :: ps) = flat ps ++ r.pre ++ r.e ++ r.g := rfl

set_option maxHeartbeats 1000000 in
theorem t34_sound : ∀ (n : Nat) (t : Buf) (i : UInt64) (o s : Buf) (p b m c q : UInt64) (pre e g : List UInt64)
    (ps : List Fr) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → o = flat ps ++ pre ++ e ++ g → b.toNat = (flat ps ++ pre).length →
    m.toNat = b.toNat + e.length → Stk s p ps → s.length ≤ 5 * i.toNat + 1 → 0 < s.length →
    o.length + owe c.toNat q.toNat + owes ps ≤ 2 * i.toNat → t.length - i.toNat < f →
    t34 n t i o s p b m c q ≠ [] →
    go f (t.drop i.toNat) ⟨pre, e, g, c.toNat, q.toNat⟩ ps = some (t34 n t i o s p b m c q) ∧
    (t34 n t i o s p b m c q).length ≤ 2 * t.length
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne => by simp [t34, bnew] at hne
  | n + 1, t, i, o, s, p, b, m, c, q, pre, e, g, ps, f, ht, hi, ho, hb, hm, hS, hs, hs0, hlen, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hsl : s.length < 2 ^ 32 := by omega
    have hol : o.length ≤ 2 ^ 25 := by omega
    have hoe : o.length = (flat ps ++ pre).length + e.length + g.length := by rw [ho]; simp; omega
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t34, ite_eq_left hlt] at hne ⊢
      have c1 : t0 t i ≠ 0 := by
        intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
      simp only [bF c1, Bool.false_eq_true, ite_false] at hne ⊢
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have hK := t31_eq t i ht hl c1
      have hAl : (slice t i.toNat (t0 t i).toNat).length = (t0 t i).toNat - i.toNat := slice_len (by omega) e2
      have copy : ∀ o' : Buf, t6 16777216 t i (t0 t i) o' = o' ++ slice t i.toNat (t0 t i).toNat :=
        fun o' => t6_eq _ t _ _ _ ht e2 (by omega) (by omega)
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      generalize hKK : t31 t i E = K at *
      rw [drop_cons' hl] at e3 ⊢
      simp only [go, e3, Option.bind_some, ← hK]
      simp only [tn0, tn1, tn2, tn3, tn4, tn5, tn6, tn7, beq_iff_eq, copy] at hne ⊢
      have IH := t34_sound n t E
      by_cases k0 : K = 0
      · -- an atom
        simp only [ite_eq_left k0] at hne ⊢
        have := IH (o ++ A) s p b m c (t35 q) pre e (g ++ A) ps f ht e2 (by rw [ho]; simp) hb hm hS (by omega) hs0
          (by rw [t35_eq, owe_atom]; simp; omega) (by omega) hne
        rw [t35_eq] at this; exact this
      simp only [ite_eq_right k0] at hne ⊢
      by_cases k1 : K = 1
      · -- an operator
        simp only [ite_eq_left k1] at hne ⊢
        by_cases q3 : q = 3
        · rw [ite_eq_left q3] at hne; exact absurd rfl hne
        rw [ite_eq_right q3] at hne
        by_cases q4 : q = 4
        · rw [ite_eq_left q4] at hne; exact absurd rfl hne
        rw [ite_eq_right q4] at hne
        rw [ite_eq_right (by simp [q3, q4])]
        rw [ite_eq_right q3, ite_eq_right q4]
        have hq : (if q = 5 then (5 : UInt64) else 2).toNat = if q = 5 then 5 else 2 := by split <;> rfl
        have := IH (o ++ A) s p b m c (if q = 5 then 5 else 2) pre e (g ++ A) ps f ht e2 (by rw [ho]; simp) hb hm hS
          (by omega) hs0 (by
            have : owe c.toNat (if q = 5 then (5 : UInt64) else 2).toNat ≤ owe c.toNat q.toNat := by
              rw [hq]; unfold owe; split <;> simp
            simp; omega) (by omega) hne
        rw [hq] at this; exact this
      simp only [ite_eq_right k1] at hne ⊢
      by_cases k2 : K = 2
      · -- `(`
        simp only [ite_eq_left k2] at hne ⊢
        have hz : (bsize o + 1).toNat = o.length + 1 := by
          rw [addN (by rw [bsz (by omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega), bsz (by omega)]; rfl
        have := IH (bpush o 6) _ (bsize s) (bsize o + 1) (bsize o + 1) 0 0 [] [] []
          (⟨pre, e, g ++ [6], c.toNat, q.toNat⟩ :: ps) f ht e2 (by rw [ho]; simp [flat_cons, bpush])
          (by rw [hz, ho]; simp [flat_cons]; omega) (by simp)
          (stk_push (g := g ++ [6]) hsl hs0 hS hb hm) (by simp [bpush]; omega) (by simp [bpush])
          (by simp [bpush, owes_cons, owe]; unfold owe at hlen; omega) (by omega) hne
        exact this
      simp only [ite_eq_right k2] at hne ⊢
      by_cases k3 : K = 3
      · -- `)`
        simp only [ite_eq_left k3] at hne ⊢
        cases ps with
        | nil =>
          have : p = 0 := hS
          rw [ite_eq_left this] at hne; exact absurd rfl hne
        | cons r ps =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
          rw [ite_eq_right h1] at hne ⊢
          by_cases h37 : t37 c q = 1
          · rw [ite_eq_left h37] at hne ⊢
            obtain ⟨x, x1, x2, x3⟩ := t36_fin (flat (r :: ps)) pre e g b m c q hb hm (by rw [← ho]; omega) h37
            rw [← ho] at x2
            simp only [x1, Option.bind_some]
            rw [x2] at hne ⊢
            have := IH (bpush (flat (r :: ps) ++ pre ++ x) 7) s (bget s (p + 4)) (bget s p) (bget s (p + 1))
              (bget s (p + 2)) (t35 (bget s (p + 3))) r.pre r.e (r.g ++ (pre ++ x ++ [7])) ps f ht e2
              (by simp [flat_cons, bpush]) h3 (by rw [h4, h3]) h7 (by omega) hs0
              (by
                rw [t35_eq, owe_atom, h5, h6]
                rw [owes_cons] at hlen
                simp [bpush, flat_cons] at hoe ⊢; omega) (by omega) hne
            rw [t35_eq, h5, h6] at this; exact this
          · rw [ite_eq_right h37] at hne; exact absurd rfl hne
      simp only [ite_eq_right k3] at hne ⊢
      by_cases k4 : K = 4
      · -- `<|`
        simp only [ite_eq_left k4] at hne ⊢
        by_cases q1 : q = 1
        · simp only [ite_eq_left q1] at hne ⊢
          have hc : (c + 1).toNat = c.toNat + 1 := addN (by
            unfold owe at hlen; have : (1 : UInt64).toNat = 1 := rfl; omega)
          have := IH (bpush o 6) s p b m (c + 1) 0 pre e (g ++ [6]) ps f ht e2 (by rw [ho]; simp [bpush]) hb hm hS
            (by omega) hs0 (by subst q1; rw [hc]; simp [bpush, owe] at hlen ⊢; omega) (by omega) hne
          rw [hc] at this; exact this
        · rw [ite_eq_right q1] at hne; exact absurd rfl hne
      simp only [ite_eq_right k4] at hne ⊢
      by_cases k5 : K = 5
      · -- `|>`
        simp only [ite_eq_left k5] at hne ⊢
        by_cases c0 : c = 0
        · rw [ite_eq_left c0] at hne
          rw [ite_eq_right (by simp [c0])]
          subst c0
          by_cases q4 : q = 4
          · subst q4
            rw [ite_eq_left rfl] at hne
            rw [ite_eq_right (by decide), ite_eq_left rfl]
            have hz : (bsize o + 2).toNat = o.length + 2 := by
              rw [addN (by rw [bsz (by omega)]; have : (2 : UInt64).toNat = 2 := rfl; omega), bsz (by omega)]; rfl
            have h33 : t33 o b m = flat ps ++ pre ++ (g ++ [6] ++ e ++ [7]) := by
              rw [ho]
              have := t33_eq (flat ps ++ pre) e g b m (by rw [← ho]; omega) hb (by rw [hm, hb])
              simp only [List.append_assoc] at this ⊢; exact this
            rw [h33] at hne ⊢
            have := IH (flat ps ++ pre ++ (g ++ [6] ++ e ++ [7])) s p b (bsize o + 2) 0 3 pre (g ++ [6] ++ e ++ [7]) [] ps f
              ht e2 (by simp) hb (by rw [hz, hoe, hb]; simp; omega) hS (by omega) hs0
              (by simp [owe] at hlen hoe ⊢; omega) (by omega) hne
            exact this
          rw [ite_eq_right q4] at hne
          have hz : (bsize o).toNat = o.length := bsz (by omega)
          have hC : ∀ (X Y : Buf), (if (0 : UInt64) = 0 then if q = 4 then X else Y else bnew) = Y := by
            intro X Y; rw [ite_eq_left rfl, ite_eq_right q4]
          have both : (q = 1 ∨ q = 2) → go f (List.drop E.toNat t) ⟨pre, e ++ g, [], (0 : UInt64).toNat, 3⟩ ps =
              some (t34 n t E o s p b (bsize o) 0 3) → t34 n t E o s p b (bsize o) 0 3 ≠ [] → True := fun _ _ _ => trivial
          by_cases q12 : q = 1 ∨ q = 2
          · rw [ite_eq_left q12]
            have hne' : t34 n t E o s p b (bsize o) 0 3 ≠ [] := by
              rcases q12 with q1 | q2
              · rw [ite_eq_left q1] at hne; exact hne
              · have q1 : ¬ q = 1 := by rw [q2]; decide
                rw [ite_eq_right q1, ite_eq_left q2] at hne; exact hne
            have hq : t34 n t E o s p b (bsize o) 0 3 = (if q = 1 then t34 n t E o s p b (bsize o) 0 3
                else if q = 2 then t34 n t E o s p b (bsize o) 0 3 else bnew) := by
              rcases q12 with q1 | q2
              · rw [ite_eq_left q1]
              · have q1 : ¬ q = 1 := by rw [q2]; decide
                rw [ite_eq_right q1, ite_eq_left q2]
            rw [← hq]
            have := IH o s p b (bsize o) 0 3 pre (e ++ g) [] ps f ht e2 (by rw [ho]; simp) hb
              (by rw [hz, hoe, hb]; simp; omega) hS (by omega) hs0
              (by
                have : owe (0 : UInt64).toNat q.toNat = 0 := by
                  rcases q12 with q1 | q2
                  · subst q1; rfl
                  · subst q2; rfl
                simp [owe] at hlen ⊢; omega) (by omega) hne'
            rw [hC]; exact this
          · have q1 : ¬ q = 1 := fun h => q12 (.inl h)
            have q2 : ¬ q = 2 := fun h => q12 (.inr h)
            rw [ite_eq_right q1, ite_eq_right q2] at hne; exact absurd rfl hne
        · rw [ite_eq_right c0] at hne; exact absurd rfl hne
      simp only [ite_eq_right k5] at hne ⊢
      by_cases k6 : K = 6
      · -- a token that ends a term and starts one
        simp only [ite_eq_left k6] at hne ⊢
        by_cases h37 : t37 c q = 1
        · rw [ite_eq_left h37] at hne ⊢
          obtain ⟨x, x1, x2, x3⟩ := t36_fin (flat ps) pre e g b m c q hb hm (by rw [← ho]; omega) h37
          rw [← ho] at x2
          simp only [x1, Option.bind_some]
          rw [x2] at hne ⊢
          have hz : (bsize (flat ps ++ pre ++ x ++ A)).toNat = (flat ps ++ pre ++ x ++ A).length :=
            bsz (by simp at hoe ⊢; omega)
          have := IH (flat ps ++ pre ++ x ++ A) s p (bsize (flat ps ++ pre ++ x ++ A)) (bsize (flat ps ++ pre ++ x ++ A))
            0 0 (pre ++ x ++ A) [] [] ps f ht e2 (by simp) (by rw [hz]; simp) (by simp) hS (by omega) hs0
            (by simp [owe] at hoe ⊢; omega) (by omega) hne
          exact this
        · rw [ite_eq_right h37] at hne; exact absurd rfl hne
      simp only [ite_eq_right k6] at hne ⊢
      by_cases c0 : c = 0
      · rw [ite_eq_left c0] at hne
        by_cases q3 : q = 3
        · rw [ite_eq_left q3] at hne; exact absurd rfl hne
        rw [ite_eq_right q3] at hne
        by_cases q4 : q = 4
        · rw [ite_eq_left q4] at hne; exact absurd rfl hne
        rw [ite_eq_right q4] at hne
        rw [ite_eq_right (by simp [c0, q3, q4])]
        subst c0
        by_cases k7 : K = 7
        · -- a token that starts a term
          simp only [ite_eq_left k7, ite_eq_right q3, ite_eq_right q4, ite_true] at hne ⊢
          have hz : (bsize (o ++ A)).toNat = (o ++ A).length := bsz (by simp; omega)
          have := IH (o ++ A) s p (bsize (o ++ A)) (bsize (o ++ A)) 0 0 (pre ++ (e ++ g) ++ A) [] [] ps f ht e2
            (by rw [ho]; simp) (by rw [hz, ho]; simp) (by simp) hS (by omega) hs0
            (by simp [owe] at hlen ⊢; omega) (by omega) hne
          exact this
        · -- any other token
          simp only [ite_eq_right k7, ite_eq_right q3, ite_eq_right q4, ite_true] at hne ⊢
          have := IH (o ++ A) s p b m 0 5 pre e (g ++ A) ps f ht e2 (by rw [ho]; simp) hb hm hS (by omega) hs0
            (by simp [owe] at hlen ⊢; omega) (by omega) hne
          exact this
      · rw [ite_eq_right c0] at hne; exact absurd rfl hne
    · -- the end of the text
      have hi' : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t34, ite_eq_right hlt, beq_iff_eq] at hne ⊢
      rw [hi', List.drop_length]
      simp only [go]
      cases ps with
      | cons r ps =>
        have h1 : p ≠ 0 := hS.1
        rw [ite_eq_right h1] at hne; exact absurd rfl hne
      | nil =>
        have h1 : p = 0 := hS
        simp only [ite_eq_left h1] at hne ⊢
        by_cases h37 : t37 c q = 1
        · simp only [ite_eq_left h37] at hne ⊢
          obtain ⟨x, x1, x2, x3⟩ := t36_fin (flat []) pre e g b m c q hb hm (by rw [← ho]; omega) h37
          rw [← ho] at x2
          rw [x2, x1]
          simp only [flat, List.nil_append, List.length_append] at hoe x3 ⊢
          exact ⟨by simp, by omega⟩
        · rw [ite_eq_right h37] at hne; exact absurd rfl hne

/-! ### is there a pipeline token: t40 -/

theorem t40_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f →
    ((t40 n t i = 1 → noPipe f (t.drop i.toNat) = true) ∧ (t40 n t i = 2 → noPipe f (t.drop i.toNat) = false))
  | 0, _, _, _, _, _, _ => by simp [t40]
  | n + 1, f, t, i, ht, hi, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t40]
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt]
      have hl := (lt_bsize ht).1 hlt
      by_cases c1 : t0 t i = 0
      · rw [ite_eq_left (bT c1)]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [ite_eq_right (bN c1)]
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have IH := t40_sound n f t (t0 t i) ht e2 (by omega)
      have hs : slice t i.toNat (t0 t i).toNat = t.getD i.toNat 0 :: slice t (i.toNat + 1) (t0 t i).toNat :=
        slice_cons e1 e2
      rw [BufL.bget_eq_getD]
      rw [drop_cons' hl] at e3 ⊢
      generalize t.getD i.toNat 0 = k at *
      by_cases k52 : k = 52
      · subst k52
        rw [ite_eq_left (bT rfl)]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        simp [noPipe, splitTok]
      rw [ite_eq_right (bN k52)]
      by_cases k53 : k = 53
      · subst k53
        rw [ite_eq_left (bT rfl)]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        simp [noPipe, splitTok]
      rw [ite_eq_right (bN k53)]
      have a1 : (slice t i.toNat (t0 t i).toNat != [52]) = true := by rw [hs]; simp [k52]
      have a2 : (slice t i.toNat (t0 t i).toNat != [53]) = true := by rw [hs]; simp [k53]
      simp only [noPipe, e3, a1, a2, Bool.true_and]
      exact IH
    · rw [ite_eq_right hlt]
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noPipe]

/-- **the pipeline pass meets its specification** -/
theorem t30_sound (t : Buf) (ht : t.length < 16777216) (h : t30 t ≠ []) :
    pipe t = some (t30 t) ∧ (t30 t).length < 16777216 := by
  have h40 := t40_sound 16777216 (t.length + 1) t 0 ht (by simp) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at h40
  unfold t30 at h ⊢
  unfold pipe
  by_cases h1 : t40 16777216 t 0 = 1
  · rw [ite_eq_left (bT h1)] at h ⊢
    rw [h40.1 h1]; exact ⟨rfl, ht⟩
  rw [ite_eq_right (bN h1)] at h ⊢
  by_cases h2 : t40 16777216 t 0 = 2
  · rw [ite_eq_left (bT h2)] at h ⊢
    rw [h40.2 h2]
    simp only at h ⊢
    generalize hO : t34 16777216 t 0 bnew (bpush bnew 0) 0 0 0 0 0 = O at h ⊢
    by_cases hlt : bsize O < 16777216
    · rw [ite_eq_left hlt] at h ⊢
      have hO' : t34 16777216 t 0 bnew (bpush bnew 0) 0 0 0 0 0 ≠ [] := by rw [hO]; exact h
      have := t34_sound 16777216 t 0 bnew (bpush bnew 0) 0 0 0 0 0 [] [] [] [] (t.length + 1) ht (by simp)
        (by simp [flat, bnew]) (by simp [flat]) (by simp) rfl (by simp [bpush, bnew]) (by simp [bpush, bnew])
        (by simp [owe, owes, bnew]) (by simp) hO'
      simp only [UInt64.toNat_zero, List.drop_zero] at this
      rw [hO] at this
      obtain ⟨this, hlO⟩ := this
      have hl : O.length < 16777216 := by
        have := UInt64.lt_iff_toNat_lt.1 hlt
        simp only [bsize] at this
        have h3 : (16777216 : UInt64).toNat = 16777216 := rfl
        rw [h3] at this
        rw [UInt64.toNat_ofNat'] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        exact this
      refine ⟨?_, hl⟩
      simp only [Bool.false_eq_true, ite_false, this, Option.bind_some]
      rw [ite_eq_left (by simpa using hl)]
    · rw [ite_eq_right hlt] at h; exact absurd rfl h
  · rw [ite_eq_right (bN h2)] at h; exact absurd rfl h

end PipeSpec

namespace DsSpec
open C

/-- the definition forms, the pipeline pass, the condition stage and the match desugaring -/
theorem t128_sound (t : Buf) (ht : t.length < 16777216) (h : t128 t ≠ []) : (FunSpec.fnDs t).bind dsQ = some (t128 t) := by
  have t20e : t20 [] = [] := by decide
  have t41e : t41 [] = [] := by decide
  have t30e : t30 [] = [] := by decide
  unfold t128 at h ⊢
  have hf := FunSpec.t127_sound t ht (by intro e; rw [e, t30e, t41e, t20e] at h; exact h rfl)
  rw [hf.1, Option.bind_some]
  unfold dsQ
  have hp := PipeSpec.t30_sound _ hf.2 (by intro e; rw [e, t41e, t20e] at h; exact h rfl)
  rw [hp.1, Option.bind_some]
  obtain ⟨c1, c2⟩ := t41_sound _ hp.2 h
  rw [c1, Option.bind_some]
  exact t20_sound _ c2 h

/-- **the scope frame, then `t128`, meet `dsM`** (the fuel-loop steps after it and `t10_sound`: WildSound.lean) -/
theorem t50_sound (t : Buf) (ht : t.length < 16777216) (h : t50 t ≠ []) : dsM t = some (t50 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  unfold t50 at h ⊢
  rw [ite_eq_left hb] at h ⊢
  unfold dsM
  by_cases h19 : t19 16777216 t 0 = 1
  · rw [ite_eq_left (bT h19)] at h ⊢
    have := t19_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h19 0 (.inl rfl) []
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [this, Option.bind_some]
    exact t128_sound t ht h
  rw [ite_eq_right (bN h19)] at h ⊢
  by_cases h192 : t19 16777216 t 0 = 2
  · rw [ite_eq_left (bT h192)] at h ⊢
    have hne : t16 16777216 t 0 0 bnew 0 bnew ≠ [] := by
      intro e; rw [e] at h
      exact h (by decide)
    obtain ⟨body, g1, g2, g3⟩ := t16_sound 16777216 t 0 0 bnew 0 bnew [] (t.length + 1) ht (by simp) (by simp) (by decide)
      (sr0 t) (by simp) (by simp [bnew]) hne
    simp only [UInt64.toNat_zero, List.drop_zero, List.map_nil] at g1
    rw [g3] at h ⊢
    simp only [bnew, List.nil_append] at h ⊢
    rw [g1, Option.bind_some]
    exact t128_sound body (by omega) h
  · rw [ite_eq_right (bN h192)] at h; exact absurd rfl h

end DsSpec
