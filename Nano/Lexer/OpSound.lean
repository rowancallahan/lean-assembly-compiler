/- Nano/Lexer/OpSound: the prefix-operator pass `C.t97` (Nano/Lexer/Dsg.lean) meets its specification `OpSpec.ops`
(Nano/Lexer/OpSpec.lean): `t97_sound : C.t97 t ≠ [] → OpSpec.ops t = some (C.t97 t)`, and with it `t50_sound` (frame,
prefix operators, pipe, conditions, match: `DsSpec.dsM`).  The stack is `DsSpec.Rep`, as in CmpSound. -/
import Nano.Lexer.PipeSound
namespace OpSpec
open C DsSpec

/-! ### one token (`t93`), the end of a prefix operator (`t92`, `t94`) -/

theorem t92_eq (o : Buf) (k : UInt64) : t92 o k = o ++ [k, 5, 255, 255, 255, 255, 255, 255, 255, 255, 7] := by
  simp [t92, bpush]

theorem t93_eq {A : List UInt64} {k q : UInt64} (hh : A.head? = some k) (hs : k ≠ 5 → k ≠ 14 → A = [k]) :
    (t93 k q).toNat = kind A q.toNat := by
  have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ k = x) := fun x a b => single_iff hh hs a b
  have q0 : (q.toNat = 0) = (q = 0) := PipeSpec.tn0 q
  have q1 : (q.toNat = 1) = (q = 1) := PipeSpec.tn1 q
  have q4 : (q.toNat = 4) = (q = 4) := PipeSpec.tn4 q
  unfold t93 kind
  simp only [sA 54 (by decide) (by decide), sA 11 (by decide) (by decide), sA 28 (by decide) (by decide),
    sA 29 (by decide) (by decide), q0, q1, q4, beq_iff_eq, apply_ite UInt64.toNat, UInt64.reduceToNat]
  by_cases a : k = 54
  · simp [a]
  by_cases b : k = 11
  · by_cases c : q = 0 <;> simp [b, c]
  by_cases c : k = 28
  · simp [c]
  simp [a, b, c]

/-- `t94` is `pop` (`h` = 3: before a shift) -/
theorem t94_sound : ∀ (n : Nat) (s : Buf) (d h : UInt64) (o : Buf) (cs : List Nat), Rep s d cs → bget s 0 = 0 →
    d.toNat < n → (t94 n s d h o).2 = o ++ (pop (h.toNat == 3) cs).1 ∧ Rep s (t94 n s d h o).1 (pop (h.toNat == 3) cs).2
  | 0, _, _, _, _, _, _, _, h => by omega
  | n + 1, s, d, h, o, cs, hr, h0, hn => by
    rw [rep_cons hr]
    simp only [t94]
    by_cases c0 : bget s d = 0
    · rw [ite_eq_left (bT c0)]
      simp only [pop, c0, UInt64.toNat_zero, true_or, ite_true, List.append_nil]
      refine ⟨trivial, ?_⟩
      rw [rep_cons hr, c0] at hr; exact hr
    have c0' := ne0 c0
    have hd := ne_bot h0 c0
    have IH := fun o' => t94_sound n s (d - 1) h o' cs.tail (rep_dec hr hd) h0 (by rw [sub1 hd]; have := ne0 hd; omega)
    rw [ite_eq_right (bN c0)]
    by_cases c1 : bget s d = 1
    · rw [ite_eq_left (bT c1)]
      by_cases h3 : h = 3
      · rw [ite_eq_left (bT h3)]
        simp only [pop, c1, h3, UInt64.reduceToNat, beq_self_eq_true, and_self, or_true, ite_true, List.append_nil]
        refine ⟨trivial, ?_⟩
        rw [rep_cons hr, c1] at hr; exact hr
      · rw [ite_eq_right (bN h3)]
        have h3' : (h.toNat == 3) = false := by simpa [PipeSpec.tn3] using h3
        rw [h3'] at IH ⊢
        simp only [pop, c1, UInt64.reduceToNat, Bool.false_eq_true, and_false, or_false, show ¬ (1 = 0) by decide, ite_false]
        refine ⟨?_, (IH _).2⟩
        rw [(IH _).1, t92_eq]; simp [close, uop]
    · rw [ite_eq_right (bN c1)]
      have c1' : (bget s d).toNat ≠ 1 := fun e => c1 (UInt64.toNat_inj.1 e)
      simp only [pop, c0', c1', false_and, or_false, ite_false]
      refine ⟨?_, (IH _).2⟩
      rw [(IH _).1, t92_eq]; simp [close, uop, c1']

theorem pop_len (s : Bool) : ∀ cs : List Nat, (pop s cs).1.length + 11 * (pop s cs).2.length = 11 * cs.length
  | [] => rfl
  | c :: r => by
    have := pop_len s r
    simp only [pop]
    split
    · simp
    · simp [close]; omega

/-! ### the rewrite (`t95`) -/

set_option maxHeartbeats 1000000 in
theorem t95_sound : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s : Buf) (q : UInt64) (o : Buf) (cs : List Nat) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → Rep s d cs → bget s 0 = 0 → s.length ≤ i.toNat + 1 →
    t.length - i.toNat < f → t95 n t i d s q o ≠ [] →
    ∃ out, go f (t.drop i.toNat) cs q.toNat = some out ∧ t95 n t i d s q o = o ++ out ∧
      out.length ≤ 11 * cs.length + 12 * (t.length - i.toNat)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne => by simp [t95, bnew] at hne
  | n + 1, t, i, d, s, q, o, cs, f, ht, hi, hr, h0, hs, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hdl : d.toNat < 16777216 := by have := hr.2.1; omega
    have q1 : 1 < q ↔ 2 ≤ q.toNat := by rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t95, ite_eq_left hlt] at hne ⊢
      have c1 : t0 t i ≠ 0 := by intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
      simp only [bF c1, Bool.false_eq_true, ite_false] at hne ⊢
      obtain ⟨e1, e2, e3, hsg, hh⟩ := tok_at t i ht hl c1
      have hK := PipeSpec.t31_eq t i ht hl c1
      have hU := t93_eq (q := q) hh hsg
      have hAl : (slice t i.toNat (t0 t i).toNat).length = (t0 t i).toNat - i.toNat := slice_len (by omega) e2
      have cp : ∀ o' : Buf, t6 16777216 t i (t0 t i) o' = o' ++ slice t i.toNat (t0 t i).toNat :=
        fun o' => t6_eq _ t _ _ _ ht e2 (by omega) (by omega)
      have IH := fun (d' : UInt64) (s' : Buf) (q' : UInt64) (o' : Buf) (cs' : List Nat) =>
        t95_sound n t (t0 t i) d' s' q' o' cs' f ht e2
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      generalize hKK : t31 t i E = K at *
      generalize hUU : t93 (bget t i) q = U at *
      rw [drop_cons' hl] at e3 ⊢
      simp only [go, e3, Option.bind_some, ← hK, ← hU]
      simp only [PipeSpec.tn0, PipeSpec.tn1, PipeSpec.tn2, PipeSpec.tn3, PipeSpec.tn4, beq_iff_eq, cp, q1] at hne ⊢
      have push : ∀ x : UInt64, Rep (t70 3 s d x) (d + 1) (x.toNat :: cs) ∧ (t70 3 s d x).length ≤ E.toNat + 1 ∧
          bget (t70 3 s d x) 0 = 0 := fun x => by
        rw [s31_3]
        obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) x
        exact ⟨r1, by omega, r3 h0⟩
      by_cases k0 : K = 0
      · -- an atom
        simp only [ite_eq_left k0] at hne ⊢
        obtain ⟨out, g1, g2, g3⟩ := IH d s 1 (o ++ A) cs hr h0 (by omega) (by omega) hne
        exact ⟨A ++ out, by rw [show (1 : UInt64).toNat = 1 from rfl] at g1; rw [g1]; rfl, by rw [g2]; simp, by simp; omega⟩
      simp only [ite_eq_right k0] at hne ⊢
      by_cases k2 : K = 2
      · -- `(`
        simp only [ite_eq_left k2] at hne ⊢
        obtain ⟨p1, p2, p3⟩ := push 0
        obtain ⟨out, g1, g2, g3⟩ := IH (d + 1) _ 0 (o ++ A) _ p1 p3 p2 (by omega) hne
        exact ⟨A ++ out, by rw [show (0 : UInt64).toNat = 0 from rfl] at g1; rw [g1]; rfl, by rw [g2]; simp,
          by simp at g3 ⊢; omega⟩
      simp only [ite_eq_right k2] at hne ⊢
      by_cases u4 : U = 4
      · rw [ite_eq_left u4] at hne; exact absurd rfl hne
      simp only [ite_eq_right u4] at hne ⊢
      by_cases u1 : U = 1
      · -- the prefix operator `-`
        subst u1
        simp only [ite_true, true_or] at hne ⊢
        obtain ⟨p1, p2, p3⟩ := push 1
        obtain ⟨out, g1, g2, g3⟩ := IH (d + 1) _ 4 (bpush o 6) _ p1 p3 p2 (by omega) hne
        exact ⟨[6] ++ out, by simp only [UInt64.reduceToNat] at g1 ⊢; rw [g1]; rfl, by rw [g2]; simp [bpush],
          by simp at g3 ⊢; omega⟩
      by_cases u2 : U = 2
      · -- `~~~`
        subst u2
        simp only [ite_true, or_true, ite_eq_right u1] at hne ⊢
        obtain ⟨p1, p2, p3⟩ := push 2
        obtain ⟨out, g1, g2, g3⟩ := IH (d + 1) _ 3 (bpush o 6) _ p1 p3 p2 (by omega) hne
        exact ⟨[6] ++ out, by simp only [UInt64.reduceToNat] at g1 ⊢; rw [g1]; rfl, by rw [g2]; simp [bpush],
          by simp at g3 ⊢; omega⟩
      simp only [u1, u2, or_self, ite_false] at hne ⊢
      by_cases q2 : 2 ≤ q.toNat
      · rw [ite_eq_left q2] at hne; exact absurd rfl hne
      simp only [ite_eq_right q2] at hne ⊢
      obtain ⟨p1, p2⟩ := t94_sound 16777216 s d U o cs hr h0 hdl
      have pl := pop_len (U.toNat == 3) cs
      by_cases k3 : K = 3
      · -- `)`
        simp only [ite_eq_left k3] at hne ⊢
        generalize t94 16777216 s d U o = P at *
        obtain ⟨d1, o1⟩ := P
        simp only at hne p1 p2 ⊢
        by_cases d0 : d1 = 0
        · rw [ite_eq_left d0] at hne; exact absurd rfl hne
        have hl1 : ¬ (pop (U.toNat == 3) cs).2.length ≤ 1 := by
          intro e; apply d0; apply (rep_len1 p2).1; have := p2.1; omega
        rw [ite_eq_right d0] at hne ⊢
        rw [ite_eq_right hl1]
        obtain ⟨out, g1, g2, g3⟩ := IH (d1 - 1) s 1 (o1 ++ A) _ (rep_dec p2 d0) h0 (by omega) (by omega) hne
        refine ⟨((pop (U.toNat == 3) cs).1 ++ A) ++ out, by rw [show (1 : UInt64).toNat = 1 from rfl] at g1; rw [g1]; rfl,
          by rw [g2, p1]; simp, ?_⟩
        simp at g3 ⊢; omega
      · -- any other token
        simp only [ite_eq_right k3] at hne ⊢
        generalize t94 16777216 s d U o = P at *
        obtain ⟨d1, o1⟩ := P
        simp only at hne p1 p2 ⊢
        obtain ⟨out, g1, g2, g3⟩ := IH d1 s (if U = 3 then 2 else 0) (o1 ++ A) _ p2 h0 (by omega) (by omega) hne
        have eq : (if U = 3 then (2 : UInt64) else 0).toNat = if U = 3 then 2 else 0 := by split <;> rfl
        rw [eq] at g1
        refine ⟨((pop (U.toNat == 3) cs).1 ++ A) ++ out, by rw [g1]; rfl, by rw [g2, p1]; simp, ?_⟩
        simp at g3 ⊢; omega
    · -- the end of the text
      have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t95, ite_eq_right hlt] at hne ⊢
      rw [hiE, List.drop_length]
      simp only [go]
      by_cases q2 : 1 < q
      · rw [ite_eq_left q2] at hne; exact absurd rfl hne
      rw [ite_eq_right q2] at hne ⊢
      obtain ⟨p1, p2⟩ := t94_sound 16777216 s d 0 o cs hr h0 hdl
      have pl := pop_len false cs
      rw [show ((0 : UInt64).toNat == 3) = false from rfl] at p1 p2
      generalize t94 16777216 s d 0 o = P at *
      obtain ⟨d1, o1⟩ := P
      simp only [beq_iff_eq] at hne p1 p2 ⊢
      by_cases d0 : d1 = 0
      · rw [ite_eq_left d0]
        rw [ite_eq_left ⟨by have := (not_congr q1).1 q2; omega, (rep_len1 p2).2 d0⟩]
        exact ⟨_, rfl, p1, by omega⟩
      · rw [ite_eq_right d0] at hne; exact absurd rfl hne

/-! ### is there a prefix operator: t96 -/

/-- the token before position `i`: it starts at `p` and its words are `P` (`p = i`, `P = []`: there is none) -/
def Prev (t : Buf) (i p : UInt64) (P : List UInt64) : Prop :=
  ((p = i) ∧ (P = [])) ∨ ((p.toNat < t.length) ∧ (t0 t p = i) ∧ (i ≠ 0) ∧ (P = slice t p.toNat i.toNat))

/-- at a `-`, the class of the token before it, as far as it matters -/
theorem prev_cls {t : Buf} {i p : UInt64} {P : List UInt64} (ht : t.length < 16777216) (h : Prev t i p P)
    (h11 : bget t i = 11) :
    ((t31 t p i = 0) ∨ (t31 t p i = 3)) ↔ (PipeSpec.cls P == 0 || PipeSpec.cls P == 3) = true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3, rfl⟩
  · have a : t31 t p p = 1 := by unfold t31; simp [h11]
    rw [a]; decide
  · have := PipeSpec.t31_eq t p ht h1 (by rw [h2]; exact h3)
    rw [h2] at this
    simp only [← this, Bool.or_eq_true, beq_iff_eq, PipeSpec.tn0, PipeSpec.tn3]

theorem t96_sound : ∀ (n f : Nat) (t : Buf) (i p : UInt64) (P : List UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → Prev t i p P →
    ((t96 n t i p = 1 → noOp f (t.drop i.toNat) P = true) ∧ (t96 n t i p = 2 → noOp f (t.drop i.toNat) P = false))
  | 0, _, _, _, _, _, _, _, _, _ => by simp [t96]
  | n + 1, f, t, i, p, P, ht, hi, hf, hp => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t96]
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt]
      have hl := (lt_bsize ht).1 hlt
      by_cases c1 : t0 t i = 0
      · rw [ite_eq_left (bT c1)]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [ite_eq_right (bN c1)]
      obtain ⟨e1, e2, e3, hsg, hh⟩ := tok_at t i ht hl c1
      have IH := t96_sound n f t (t0 t i) i (slice t i.toNat (t0 t i).toNat) ht e2 (by omega) (.inr ⟨hl, rfl, c1, rfl⟩)
      have hc := prev_cls ht hp
      generalize slice t i.toNat (t0 t i).toNat = A at *
      have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ bget t i = x) := fun x a b => single_iff hh hsg a b
      rw [drop_cons' hl] at e3 ⊢
      simp only [noOp, e3]
      by_cases k54 : bget t i = 54
      · rw [ite_eq_left (bT k54), (sA 54 (by decide) (by decide)).2 k54]
        exact ⟨fun h => absurd h (by decide), fun _ => by simp⟩
      rw [ite_eq_right (bN k54), show (A != [54]) = true by simp [sA 54 (by decide) (by decide), k54], Bool.true_and]
      by_cases k11 : bget t i = 11
      · rw [ite_eq_left (bT k11)]
        have hc := hc k11
        rw [show (A != [11]) = false by simp [sA 11 (by decide) (by decide), k11], Bool.false_or]
        by_cases a0 : t31 t p i = 0
        · rw [ite_eq_left (bT a0), hc.1 (.inl a0), Bool.true_and]; exact IH
        rw [ite_eq_right (bN a0)]
        by_cases a3 : t31 t p i = 3
        · rw [ite_eq_left (bT a3), hc.1 (.inr a3), Bool.true_and]; exact IH
        rw [ite_eq_right (bN a3)]
        have hf : (PipeSpec.cls P == 0 || PipeSpec.cls P == 3) = false := by
          rw [Bool.eq_false_iff]; intro e; rcases hc.2 e with e | e
          · exact a0 e
          · exact a3 e
        rw [hf]; exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
      · rw [ite_eq_right (bN k11), show (A != [11]) = true by simp [sA 11 (by decide) (by decide), k11], Bool.true_or,
          Bool.true_or, Bool.true_and]
        exact IH
    · rw [ite_eq_right hlt]
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noOp]

/-- **the prefix-operator pass meets its specification** -/
theorem t97_sound (t : Buf) (ht : t.length < 16777216) (h : t97 t ≠ []) :
    ops t = some (t97 t) ∧ (t97 t).length < 16777216 := by
  have h96 := t96_sound 16777216 (t.length + 1) t 0 0 [] ht (by simp) (by simp) (.inl ⟨rfl, rfl⟩)
  simp only [UInt64.toNat_zero, List.drop_zero] at h96
  unfold t97 at h ⊢
  unfold ops
  by_cases h1 : t96 16777216 t 0 0 = 1
  · rw [ite_eq_left (bT h1)] at h ⊢
    rw [h96.1 h1]; exact ⟨rfl, ht⟩
  rw [ite_eq_right (bN h1)] at h ⊢
  by_cases h2 : t96 16777216 t 0 0 = 2
  · rw [ite_eq_left (bT h2)] at h ⊢
    rw [h96.2 h2]
    simp only at h ⊢
    by_cases hlt : bsize (t95 16777216 t 0 0 (bpush bnew 0) 0 bnew) < 16777216
    · rw [ite_eq_left hlt] at h ⊢
      obtain ⟨out, g1, g2, g3⟩ := t95_sound 16777216 t 0 0 (bpush bnew 0) 0 bnew [0] (t.length + 1) ht (by simp) rep0 rfl
        (by simp [bpush, bnew]) (by simp) h
      simp only [UInt64.toNat_zero, List.drop_zero] at g1
      rw [g2] at hlt ⊢
      simp only [bnew, List.nil_append] at hlt ⊢
      have hl : out.length < 16777216 := by
        rw [UInt64.lt_iff_toNat_lt] at hlt; simp [bsize] at hlt; simp at g3; omega
      refine ⟨?_, hl⟩
      simp only [Bool.false_eq_true, ite_false, g1, Option.bind_some]
      rw [ite_eq_left (by simpa using hl)]
    · rw [ite_eq_right hlt] at h; exact absurd rfl h
  · rw [ite_eq_right (bN h2)] at h; exact absurd rfl h

end OpSpec

namespace DsSpec
open C

/-- **frame, prefix operators, pipeline pass, condition stage and match desugaring meet `dsM`** (the fuel-loop steps after it and `t10_sound`:
WildSound.lean) -/
theorem t50_sound (t : Buf) (ht : t.length < 16777216) (h : t50 t ≠ []) : dsM t = some (t50 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  have t20e : t20 [] = [] := by decide
  have t41e : t41 [] = [] := by decide
  have t30e : t30 [] = [] := by decide
  unfold t50 at h ⊢
  rw [ite_eq_left hb] at h ⊢
  unfold dsM
  by_cases h19 : t19 16777216 t 0 = 1
  · rw [ite_eq_left (bT h19)] at h ⊢
    have := t19_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h19 0 (.inl rfl) []
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [this, Option.bind_some]
    have ho := OpSpec.t97_sound t ht (by intro e; rw [e, t30e, t41e, t20e] at h; exact h rfl)
    rw [ho.1, Option.bind_some]
    have hp := PipeSpec.t30_sound _ ho.2 (by intro e; rw [e, t41e, t20e] at h; exact h rfl)
    rw [hp.1, Option.bind_some]
    obtain ⟨c1, c2⟩ := t41_sound _ hp.2 h
    rw [c1, Option.bind_some]
    exact t20_sound _ c2 h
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
    have ho := OpSpec.t97_sound body (by omega) (by intro e; rw [e, t30e, t41e, t20e] at h; exact h rfl)
    rw [ho.1, Option.bind_some]
    have hp := PipeSpec.t30_sound _ ho.2 (by intro e; rw [e, t41e, t20e] at h; exact h rfl)
    rw [hp.1, Option.bind_some]
    obtain ⟨c1, c2⟩ := t41_sound _ hp.2 h
    rw [c1, Option.bind_some]
    exact t20_sound _ c2 h
  · rw [ite_eq_right (bN h192)] at h; exact absurd rfl h

end DsSpec
