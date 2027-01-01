/- Nano/Lexer/OpSound: the pass of the operator forms `C.t97` (Nano/Lexer/Dsg.lean) meets its specification `OpSpec.ops`
(Nano/Lexer/OpSpec.lean): `t97_sound : C.t97 t ≠ [] → OpSpec.ops t = some (C.t97 t)`, and with it `t50_sound` (frame,
operator forms, pipe, conditions, match: `DsSpec.dsM`).  The stack is `DsSpec.Rep`, as in CmpSound. -/
import Nano.Lexer.PipeSound
import Nano.Lexer.DotSound
import Nano.Lexer.PrjSound
import Nano.Lexer.BldTop
import Nano.Lexer.ElmSound
-- Lean 4.37 would decide `∀ c ∈ list` over all 2^64 numbers (`UInt64.instDecidableForall`): the list's elements first
attribute [local instance 2000] List.decidableBAll
namespace OpSpec
open C DsSpec

/-! ### one token (`t93`), the end of a prefix operator (`t103`, `t94`) -/

theorem t103_eq (o : Buf) (k : UInt64) : t103 o k = o ++ [k, 5, 255, 255, 255, 255, 255, 255, 255, 255] := by
  simp [t103, bpush]

theorem t93_eq {A : List UInt64} {k q : UInt64} (hh : A.head? = some k) (hs : k ≠ 5 → k ≠ 14 → A = [k]) :
    (t93 k q).toNat = kind A q.toNat := by
  have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ k = x) := fun x a b => single_iff hh hs a b
  have q0 : (q.toNat = 0) = (q = 0) := PipeSpec.tn0 q
  have q1 : (q.toNat = 1) = (q = 1) := PipeSpec.tn1 q
  have q4 : (q.toNat = 4) = (q = 4) := PipeSpec.tn4 q
  have q5 : (q.toNat = 5) = (q = 5) := PipeSpec.tn5 q
  unfold t93 kind
  simp only [sA 54 (by decide) (by decide), sA 11 (by decide) (by decide), sA 28 (by decide) (by decide),
    sA 29 (by decide) (by decide), sA 55 (by decide) (by decide), q0, q1, q4, q5, beq_iff_eq, apply_ite UInt64.toNat, UInt64.reduceToNat]
  by_cases a : k = 54
  · by_cases c : q = 1 <;> simp [a, c]
  by_cases b : k = 11
  · by_cases c : q = 0 <;> simp [b, c]
  by_cases c : k = 28
  · simp [c]
  by_cases d : k = 29
  · simp [d]
  simp [a, b, c, d]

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
        simp only [pop, c1, UInt64.reduceToNat, Nat.reduceLeDiff, Bool.false_eq_true, and_false, or_false, Nat.one_ne_zero, ite_false]
        refine ⟨?_, (IH _).2⟩
        rw [(IH _).1, t103_eq]; simp [close, t90, bpush]
    rw [ite_eq_right (bN c1)]
    have c1' : (bget s d).toNat ≠ 1 := fun e => c1 (UInt64.toNat_inj.1 e)
    by_cases c2 : bget s d = 2
    · rw [ite_eq_left (bT c2)]
      simp only [pop, c2, UInt64.reduceToNat, show ¬ (2 = 0 ∨ 3 ≤ 2 ∨ (2 = 1 ∧ (h.toNat == 3) = true)) by simp, ite_false]
      refine ⟨?_, (IH _).2⟩
      rw [(IH _).1, t103_eq]; simp [close, bpush]
    · rw [ite_eq_right (bN c2)]
      have c2' : (bget s d).toNat ≠ 2 := fun e => c2 (UInt64.toNat_inj.1 e)
      simp only [pop, show ((bget s d).toNat = 0 ∨ 3 ≤ (bget s d).toNat ∨ ((bget s d).toNat = 1 ∧ (h.toNat == 3) = true)) from
        .inr (.inl (by omega)), ite_true, List.append_nil]
      refine ⟨trivial, ?_⟩
      rw [← rep_cons hr]; exact hr

theorem pop_len (s : Bool) : ∀ cs : List Nat, (pop s cs).1.length + 21 * (pop s cs).2.length ≤ 21 * cs.length
  | [] => Nat.le_refl _
  | c :: r => by
    have := pop_len s r
    simp only [pop]
    split
    · simp
    · have hc : (close c).length ≤ 21 := by unfold close; (repeat' split) <;> simp
      simp only [List.length_append, List.length_cons]; omega

/-! ### the operator of a name token (`t98`, `t99`) -/

theorem identTok_shape : ∀ (n : Nat) (l w r : List UInt64), l.length ≤ n → identTok l = some (w, r) →
    ∃ cs : List UInt64, w = cs.flatMap (fun c => [1, c]) ++ [0] ∧ l = w ++ r
  | 0, l, w, r, hn, h => by
    cases l with
    | nil => simp [identTok] at h
    | cons _ _ => simp at hn
  | n + 1, l, w, r, hn, h => by
    unfold identTok at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨[], rfl, rfl⟩
    · rename_i b r'
      obtain ⟨⟨w1, r1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨cs, e1, e2⟩ := identTok_shape n r' w1 r1 (by simp at hn; omega) h1
      exact ⟨b :: cs, by rw [e1]; simp, by rw [e2]; simp⟩
    · cases h

/-- a name's letters read as a number, 6 bits each -/
def num (cs : List UInt64) (h : Nat) : Nat := cs.foldl (fun h c => h * 64 + (c.toNat - 64)) h
/-- the letters that `num` tells apart -/
def Let (cs : List UInt64) : Prop := ∀ c ∈ cs, 65 ≤ c.toNat ∧ c.toNat ≤ 127

theorem num_inj {cs ds : List UInt64} (hc : Let cs) (hd : Let ds) (h : num cs 0 = num ds 0) : cs = ds := by
  unfold num at h
  rw [List.foldl_eq_foldr_reverse, List.foldl_eq_foldr_reverse] at h
  have key : ∀ as bs : List UInt64, Let as → Let bs → as.foldr (fun c h => h * 64 + (c.toNat - 64)) 0 =
      bs.foldr (fun c h => h * 64 + (c.toNat - 64)) 0 → as = bs := by
    intro as
    induction as with
    | nil =>
      intro bs _ hb e
      cases bs with
      | nil => rfl
      | cons b bs => have := hb b (by simp); simp at e; omega
    | cons a as ih =>
      intro bs ha hb e
      have ha1 := ha a (by simp)
      cases bs with
      | nil => simp at e; omega
      | cons b bs =>
        have hb1 := hb b (by simp)
        simp only [List.foldr_cons] at e
        have e1 : a.toNat = b.toNat := by omega
        rw [UInt64.toNat_inj.1 e1, ih bs (fun c hc => ha c (by simp [hc])) (fun c hc => hb c (by simp [hc])) (by omega)]
  exact List.reverse_inj.1 (key _ _ (fun c h => hc c (by simpa using h)) (fun c h => hd c (by simpa using h)) h)

theorem t98_sound : ∀ (n : Nat) (t : Buf) (i e h : UInt64) (cs R : List UInt64) (k : Nat), t.length < 16777216 →
    t.drop i.toNat = cs.flatMap (fun c => [1, c]) ++ 0 :: R → e.toNat = i.toNat + 2 * cs.length + 1 → i.toNat ≤ t.length →
    h.toNat < 64 ^ k → k + cs.length ≤ 10 → cs.length < n →
    (Let cs → (t98 n t i e h).toNat = num cs h.toNat) ∧ (t98 n t i e h ≠ 0 → Let cs)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hn => by omega
  | n + 1, t, i, e, h, cs, R, k, ht, hd, he, hi, hh, hk, hn => by
    have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
    simp only [t98]
    cases cs with
    | nil =>
      have hlt : ¬ i + 1 < e := by rw [UInt64.lt_iff_toNat_lt, i1, he]; simp
      rw [ite_eq_right hlt]
      exact ⟨fun _ => rfl, fun _ c hc => by simp at hc⟩
    | cons c cs =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hd he hk hn
      have hl : i.toNat + 2 < t.length := by
        have := congrArg List.length hd; simp at this; omega
      have hlt : i + 1 < e := by rw [UInt64.lt_iff_toNat_lt, i1, he]; omega
      have d1 : t.drop (i.toNat + 1) = c :: (cs.flatMap (fun c => [1, c]) ++ 0 :: R) := by
        rw [drop_cons' (by omega)] at hd; exact (List.cons.inj hd).2
      have d2 : t.drop (i.toNat + 2) = cs.flatMap (fun c => [1, c]) ++ 0 :: R := by
        rw [drop_cons' (by omega)] at d1; exact (List.cons.inj d1).2
      have hc : bget t (i + 1) = c := by
        rw [BufL.bget_eq_getD, i1]; rw [drop_cons' (by omega)] at d1; exact (List.cons.inj d1).1
      rw [ite_eq_left hlt, hc]
      by_cases c65 : c < 65
      · rw [ite_eq_left c65]
        rw [UInt64.lt_iff_toNat_lt] at c65; simp only [UInt64.reduceToNat] at c65
        exact ⟨fun hL => by have := hL c (by simp); omega, fun h => absurd rfl h⟩
      rw [ite_eq_right c65]
      by_cases c127 : 127 < c
      · rw [ite_eq_left c127]
        rw [UInt64.lt_iff_toNat_lt] at c127; simp only [UInt64.reduceToNat] at c127
        exact ⟨fun hL => by have := hL c (by simp); omega, fun h => absurd rfl h⟩
      rw [ite_eq_right c127]
      rw [UInt64.lt_iff_toNat_lt] at c65 c127
      simp only [UInt64.reduceToNat] at c65 c127
      have c1 : (c - 64).toNat = c.toNat - 64 := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)
      have hp : 64 ^ k ≤ 64 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : (h * 64 + (c - 64)).toNat = h.toNat * 64 + (c.toNat - 64) := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, c1]; simp only [UInt64.reduceToNat]; omega
      have i2 : (i + 2).toNat = i.toNat + 2 := add2 (by omega)
      obtain ⟨a1, a2⟩ := t98_sound n t (i + 2) e (h * 64 + (c - 64)) cs R (k + 1) ht (by rw [i2]; exact d2) (by rw [i2]; omega)
        (by omega) (by rw [h1, Nat.pow_succ]; omega) (by omega) (by omega)
      refine ⟨fun hL => by rw [a1 (fun x hx => hL x (by simp [hx])), h1]; rfl, fun hne x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact a2 hne x hx

/-- `t100`: the letters of a name token as a number; 0 when it is no name of at most 10 letters -/
theorem t100_sound (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (c1 : t0 t i ≠ 0) :
    (∀ cs, slice t i.toNat (t0 t i).toNat = ident cs → Let cs → cs.length ≤ 10 → (t100 t i (t0 t i)).toNat = num cs 0) ∧
    (t100 t i (t0 t i) ≠ 0 → ∃ cs, slice t i.toNat (t0 t i).toNat = ident cs ∧ Let cs ∧ (t100 t i (t0 t i)).toNat = num cs 0) := by
  obtain ⟨e1, e2, e3, -, hh⟩ := tok_at t i ht hl c1
  have hAl : (slice t i.toNat (t0 t i).toNat).length = (t0 t i).toNat - i.toNat := slice_len (by omega) e2
  have hsp := slice_app (t := t) (Nat.le_of_lt e1)
  generalize t0 t i = E at *
  generalize slice t i.toNat E.toNat = A at *
  have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  -- a name token: `t98` on its letters
  have key : ∀ cs, A = ident cs → bget t i = 14 ∧ (E < i + 23 ↔ cs.length ≤ 10) ∧ (cs.length ≤ 10 →
      (Let cs → (t98 16777216 t (i + 1) E 0).toNat = num cs 0) ∧ (t98 16777216 t (i + 1) E 0 ≠ 0 → Let cs)) := fun cs hA => by
    have h1 : A.length = 2 * cs.length + 2 := by
      rw [hA]; simp [ident, List.length_flatMap, List.map_const', List.sum_replicate_nat]; omega
    have hlen : E.toNat = i.toNat + 1 + 2 * cs.length + 1 := by omega
    refine ⟨by rw [hA] at hh; simpa [ident] using hh.symm, ?_, fun h10 => ?_⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    · have hd1 : t.drop (i.toNat + 1) = cs.flatMap (fun c => [1, c]) ++ 0 :: t.drop E.toNat := by
        rw [hA, drop_cons' hl] at hsp
        have := (List.cons.inj hsp).2
        rw [this]; simp
      exact t98_sound 16777216 t (i + 1) E 0 cs (t.drop E.toNat) 0 ht (by rw [i1]; exact hd1) (by rw [i1]; omega)
        (by omega) (by decide) (by omega) (by omega)
  unfold t100
  refine ⟨fun cs hA hL h10 => ?_, fun hne => ?_⟩
  · obtain ⟨k14, k23, k⟩ := key cs hA
    rw [ite_eq_left (bT k14), ite_eq_left (k23.2 h10)]; exact (k h10).1 hL
  · by_cases k14 : bget t i = 14
    case neg => rw [ite_eq_right (bN k14)] at hne; exact absurd rfl hne
    obtain ⟨cs, hA⟩ : ∃ cs, A = ident cs := by
      rw [drop_cons' hl, ← BufL.bget_eq_getD, k14] at e3
      simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true] at e3
      obtain ⟨⟨w, r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e3
      simp only [Prod.mk.injEq] at h2
      obtain ⟨cs, e, -⟩ := identTok_shape _ _ _ _ (Nat.le_refl _) h1
      exact ⟨cs, by rw [← h2.1, e]; rfl⟩
    obtain ⟨-, k23, k⟩ := key cs hA
    rw [ite_eq_left (bT k14)] at hne ⊢
    by_cases h23 : E < i + 23
    case neg => rw [ite_eq_right h23] at hne; exact absurd rfl hne
    rw [ite_eq_left h23] at hne ⊢
    have hL := (k (k23.1 h23)).2 hne
    exact ⟨cs, hA, hL, (k (k23.1 h23)).1 hL⟩

/-- every row of `methods` is found, by a name of letters -/
theorem methods_ok : ∀ e ∈ methods, mtag (ident e.1) = some e.2 ∧ ∀ c ∈ e.1, 65 ≤ c.toNat ∧ c.toNat ≤ 127 := by decide

/-- `t99` finds only what `mtag` finds -/
theorem t99_sound (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (c1 : t0 t i ≠ 0)
    (h : t99 t i (t0 t i) ≠ 0) : mtag (slice t i.toNat (t0 t i).toNat) = some (t99 t i (t0 t i)) := by
  have h100 := t100_sound t i ht hl c1
  generalize t0 t i = E at *
  generalize slice t i.toNat E.toNat = A at *
  unfold t99 at h ⊢
  simp only at h ⊢
  generalize t100 t i E = V at *
  have h0 : V ≠ 0 := by rintro rfl; exact h (by decide)
  obtain ⟨cs, hA, a1, a2⟩ := h100.2 h0
  have row : ∀ v k : UInt64, V = v → (∃ e ∈ methods, e.2 = k ∧ v.toNat = num e.1 0) → mtag A = some k := by
    rintro v k rfl ⟨e, hm, rfl, he⟩
    obtain ⟨r1, r2⟩ := methods_ok _ hm
    rw [hA, num_inj a1 r2 (by rw [← he, a2])]; exact r1
  repeat first
    | exact absurd rfl h
    | (split at h
       · rename_i hv
         rw [ite_eq_left hv]
         exact row _ _ (beq_iff_eq.1 hv) (by decide)
       rename_i hv
       rw [ite_eq_right hv])

/-! ### `max` and `min` (`t101`, `t102`) -/

/-- `t100` tells `max` and `min` from all other tokens -/
theorem fn_eq (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (c1 : t0 t i ≠ 0) :
    fn (slice t i.toNat (t0 t i).toNat) =
      if t100 t i (t0 t i) = 186488 then some 48 else if t100 t i (t0 t i) = 186990 then some 49 else none := by
  obtain ⟨h1, h2⟩ := t100_sound t i ht hl c1
  generalize t100 t i (t0 t i) = V at *
  generalize slice t i.toNat (t0 t i).toNat = A at *
  have L : Let [109, 97, 120] ∧ Let [109, 105, 110] := by constructor <;> (unfold Let; decide)
  by_cases v1 : V = 186488
  · obtain ⟨cs, hA, a1, a2⟩ := h2 (by rw [v1]; decide)
    rw [ite_eq_left v1, hA, num_inj a1 L.1 (by rw [← a2, v1]; decide)]; decide
  by_cases v2 : V = 186990
  · obtain ⟨cs, hA, a1, a2⟩ := h2 (by rw [v2]; decide)
    rw [ite_eq_right v1, ite_eq_left v2, hA, num_inj a1 L.2 (by rw [← a2, v2]; decide)]; decide
  rw [ite_eq_right v1, ite_eq_right v2]
  have n1 : ident [109, 97, 120] ≠ A := fun e =>
    v1 (UInt64.toNat_inj.1 (by rw [h1 _ e.symm L.1 (by decide)]; decide))
  have n2 : ident [109, 105, 110] ≠ A := fun e =>
    v2 (UInt64.toNat_inj.1 (by rw [h1 _ e.symm L.2 (by decide)]; decide))
  simp [fn, fns, n1, n2]

theorem head55 {t : Buf} {e : UInt64} : ((t.drop e.toNat).head? = some 55) = (bget t e = 55) := by
  rw [List.head?_drop, BufL.bget_eq_getD, List.getD_eq_getElem?_getD]
  cases t[e.toNat]? with
  | none => simp
  | some b => simp

/-- what `t101` finds: 2 no `max` or `min`, 1 no two operands, else the end `h` of the second one -/
theorem t101_sound (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (c1 : t0 t i ≠ 0)
    (h0 : t101 t i (t0 t i) ≠ 0) :
    (t101 t i (t0 t i) = 2 ∧ fn (slice t i.toNat (t0 t i).toNat) = none) ∨
    ∃ k, fn (slice t i.toNat (t0 t i).toNat) = some k ∧
      ((t101 t i (t0 t i) = 1 ∧ two (t.drop (t0 t i).toNat) = none) ∨
       (2 < t101 t i (t0 t i) ∧ (k = 48 ↔ t100 t i (t0 t i) = 186488) ∧
        (t0 t i).toNat < (t0 t (t0 t i)).toNat ∧ (t0 t (t0 t i)).toNat < (t101 t i (t0 t i)).toNat ∧
        (t101 t i (t0 t i)).toNat ≤ t.length ∧
        two (t.drop (t0 t i).toNat) = some (slice t (t0 t i).toNat (t0 t (t0 t i)).toNat,
          slice t (t0 t (t0 t i)).toNat (t101 t i (t0 t i)).toNat, t.drop (t101 t i (t0 t i)).toNat))) := by
  have hf := fn_eq t i ht hl c1
  obtain ⟨e1, e2, -, -, -⟩ := tok_at t i ht hl c1
  generalize t0 t i = E at *
  generalize slice t i.toNat E.toNat = A at *
  unfold t101 at h0 ⊢
  simp only at h0 ⊢
  generalize t100 t i E = V at *
  have hf' : (fn A = none ∧ (if V == 186488 then 186990 else V) ≠ 186990) ∨
      ∃ k, fn A = some k ∧ (k = 48 ↔ V = 186488) ∧ (if V == 186488 then 186990 else V) = 186990 := by
    rw [hf]
    by_cases v1 : V = 186488
    · subst v1; exact .inr ⟨48, by decide, by decide, by decide⟩
    by_cases v2 : V = 186990
    · subst v2; exact .inr ⟨49, by decide, by decide, by decide⟩
    exact .inl (by simp [v1, v2])
  rcases hf' with ⟨f1, f2⟩ | ⟨k, f1, f2, f3⟩
  · rw [ite_eq_right (bN f2)]; exact .inl ⟨rfl, f1⟩
  rw [ite_eq_left (bT f3)] at h0 ⊢
  refine .inr ⟨k, f1, ?_⟩
  by_cases hE : E < bsize t
  case neg =>
    rw [ite_eq_right hE]
    have : E.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hE; omega
    exact .inl ⟨rfl, by rw [this, List.drop_length]; rfl⟩
  rw [ite_eq_left hE] at h0 ⊢
  have hEl := (lt_bsize ht).1 hE
  by_cases g0 : t0 t E = 0
  · rw [ite_eq_left (bT g0)] at h0; exact absurd rfl h0
  rw [ite_eq_right (bN g0)] at h0 ⊢
  obtain ⟨g1, g2, g3, -, -⟩ := tok_at t E ht hEl g0
  have hK := PipeSpec.t31_eq t E ht hEl g0
  generalize t0 t E = G at *
  by_cases k0 : t31 t E G = 0
  case neg =>
    rw [ite_eq_right (bN k0)]
    refine .inl ⟨rfl, ?_⟩
    simp only [two, g3, Option.bind_some]
    rw [ite_eq_right (by rw [← hK, PipeSpec.tn0]; exact k0)]
  rw [ite_eq_left (bT k0)] at h0 ⊢
  have k0' : PipeSpec.cls (slice t E.toNat G.toNat) = 0 := by rw [← hK, k0]; rfl
  by_cases hG : G < bsize t
  case neg =>
    rw [ite_eq_right hG]
    have : G.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hG; omega
    refine .inl ⟨rfl, ?_⟩
    simp only [two, g3, Option.bind_some]
    rw [ite_eq_left k0', this, List.drop_length]; rfl
  rw [ite_eq_left hG] at h0 ⊢
  have hGl := (lt_bsize ht).1 hG
  by_cases h00 : t0 t G = 0
  · rw [ite_eq_left (bT h00)] at h0; exact absurd rfl h0
  rw [ite_eq_right (bN h00)] at h0 ⊢
  obtain ⟨u1, u2, u3, -, -⟩ := tok_at t G ht hGl h00
  have hK2 := PipeSpec.t31_eq t G ht hGl h00
  generalize t0 t G = H at *
  have h2 : two (t.drop E.toNat) = if PipeSpec.cls (slice t G.toNat H.toNat) = 0 ∧ (t.drop H.toNat).head? ≠ some 55 then
      some (slice t E.toNat G.toNat, slice t G.toNat H.toNat, t.drop H.toNat) else none := by
    simp only [two, g3, Option.bind_some, ite_eq_left k0', u3]
  rw [h2]
  by_cases k1 : t31 t G H = 0
  case neg =>
    rw [ite_eq_right (bN k1)]
    exact .inl ⟨rfl, ite_eq_right (fun h => k1 (by rw [← PipeSpec.tn0, hK2]; exact h.1))⟩
  rw [ite_eq_left (bT k1)] at h0 ⊢
  by_cases k55 : bget t H = 55
  · rw [ite_eq_left (bT k55)]
    exact .inl ⟨rfl, ite_eq_right (fun h => h.2 (by rw [head55]; exact k55))⟩
  rw [ite_eq_right (bN k55)]
  refine .inr ⟨?_, f2, g1, u1, u2, ite_eq_left ⟨by rw [← hK2, k1]; rfl, by rw [ne_eq, head55]; exact k55⟩⟩
  rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega

theorem t102_eq (t : Buf) (i c h m k : UInt64) (o : Buf) (ht : t.length < 16777216) (h1 : i.toNat < c.toNat)
    (h2 : c.toNat < h.toNat) (h3 : h.toNat ≤ t.length) (hk : k = 48 ↔ m = 186488) :
    t102 t i c h m o = o ++ sel k (slice t i.toNat c.toNat) (slice t c.toNat h.toNat) := by
  have c1 : ∀ o' : Buf, t6 16777216 t i c o' = o' ++ slice t i.toNat c.toNat :=
    fun o' => t6_eq _ t _ _ _ ht (by omega) (by omega) (by omega)
  have c2 : ∀ o' : Buf, t6 16777216 t c h o' = o' ++ slice t c.toNat h.toNat :=
    fun o' => t6_eq _ t _ _ _ ht h3 (by omega) (by omega)
  unfold t102 sel
  by_cases hm : m = 186488
  · simp [c1, c2, bpush, hm, hk.2 hm]
  · simp [c1, c2, bpush, hm, mt hk.1 hm]

/-! ### the rewrite (`t95`) -/

/-- the state after an operand -/
theorem after_eq {s : Buf} {d : UInt64} {cs : List Nat} (hr : Rep s d cs) :
    (if bget s d < 3 then (1 : UInt64) else 6).toNat = after cs := by
  have e : after cs = if 3 ≤ (bget s d).toNat then 6 else 1 := by rw [rep_cons hr]; rfl
  rw [e]
  by_cases h : bget s d < 3
  · rw [ite_eq_left h]
    rw [UInt64.lt_iff_toNat_lt] at h; simp only [UInt64.reduceToNat] at h
    rw [ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h]
    rw [UInt64.lt_iff_toNat_lt] at h; simp only [UInt64.reduceToNat] at h
    rw [ite_eq_left (by omega)]; rfl

set_option maxHeartbeats 2000000 in
theorem t95_sound : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s : Buf) (q : UInt64) (o : Buf) (cs : List Nat) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → Rep s d cs → bget s 0 = 0 → s.length ≤ i.toNat + 1 →
    (q = 6 → 3 ≤ (bget s d).toNat) → 2 * (t.length - i.toNat) + (if q = 6 then 1 else 0) < f → t95 n t i d s q o ≠ [] →
    ∃ out, go f (t.drop i.toNat) cs q.toNat = some out ∧ t95 n t i d s q o = o ++ out ∧
      out.length ≤ 21 * cs.length + 22 * (t.length - i.toNat) + (if q = 6 then 16 else 0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne => by simp [t95, bnew] at hne
  | n + 1, t, i, d, s, q, o, cs, f, ht, hi, hr, h0, hs, h6, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hdl : d.toNat < 16777216 := by have := hr.2.1; omega
    have q1 : 1 < q ↔ 2 ≤ q.toNat := by rw [UInt64.lt_iff_toNat_lt]; exact Iff.rfl
    have q6 : (q.toNat = 6) = (q = 6) := PipeSpec.tn6 q
    have hcs := rep_cons hr
    by_cases hq6 : q = 6
    · -- an argument ended
      have h3 := h6 hq6
      have hd : d ≠ 0 := by rintro rfl; rw [h0] at h3; simp at h3
      have c1 := hr.1
      have hd0 := ne0 hd
      have IH := fun (d' : UInt64) (s' : Buf) (q' : UInt64) (o' : Buf) (cs' : List Nat) =>
        t95_sound n t i d' s' q' o' cs' f ht hi
      simp only [t95, t104, go, ite_true, hq6] at hne hf ⊢
      have hh : cs.headD 0 = (bget s d).toNat := by rw [hcs]; rfl
      rw [hh]
      by_cases c3 : bget s d = 3
      · simp only [ite_true, c3, UInt64.reduceToNat] at hne ⊢
        obtain ⟨out, g1, g2, g3⟩ := IH (d - 1) s 1 (bpush o 7) cs.tail (rep_dec hr hd) h0 hs (fun e => absurd e (by decide)) (by rw [ite_eq_right (by decide)]; omega) hne
        rw [ite_eq_right (by decide)] at g3
        exact ⟨[7] ++ out, by rw [show (1 : UInt64).toNat = 1 from rfl] at g1; simp only [g1, Option.map_some], by rw [g2]; simp [bpush],
          by simp at g3 ⊢; omega⟩
      · have c3' : (bget s d).toNat ≠ 3 := fun e => c3 (UInt64.toNat_inj.1 e)
        simp only [bF c3, Bool.false_eq_true, ite_false, c3'] at hne ⊢
        obtain ⟨r1, r2, r3⟩ := rep_bset hr h0 hd 3
        obtain ⟨out, g1, g2, g3⟩ := IH d (bset s d 3) 5 (bpush (bpush (bpush (bpush (bpush (t103 (bpush o 26) 6) 8) 3) 7) 7) (bget s d - 3)) _ r1 r3 (by omega) (fun e => absurd e (by decide)) (by rw [ite_eq_right (by decide)]; omega) hne
        rw [ite_eq_right (by decide)] at g3
        have e3 : UInt64.ofNat ((bget s d).toNat - 3) = bget s d - 3 := by
          apply UInt64.toNat_inj.1
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h3), UInt64.toNat_ofNat']
          simp only [UInt64.reduceToNat]
          have := (bget s d).toNat_lt; omega
        rw [e3]
        exact ⟨(close 3 ++ [bget s d - 3]) ++ out, by
          rw [show (5 : UInt64).toNat = 5 from rfl, show (3 : UInt64).toNat = 3 from rfl] at g1
          rw [ite_eq_left (by decide), ite_eq_right (by omega), g1]; rfl,
          by rw [g2, t103_eq]; simp [bpush, close], by simp [close] at g3 ⊢; omega⟩
    have hq6' : ¬ q.toNat = 6 := by rw [q6]; exact hq6
    rw [ite_eq_right hq6] at hf ⊢
    simp only [go, hq6', ite_false]
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      have hdne : t.drop i.toNat ≠ [] := by simp; omega
      simp only [t95, t104, bF hq6, Bool.false_eq_true, ite_false, ite_eq_left hlt] at hne ⊢
      rw [ite_eq_right hdne]
      have c1 : t0 t i ≠ 0 := by intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
      simp only [bF c1, Bool.false_eq_true, ite_false] at hne ⊢
      obtain ⟨e1, e2, e3, hsg, hh⟩ := tok_at t i ht hl c1
      have hK := PipeSpec.t31_eq t i ht hl c1
      have hU := t93_eq (q := q) hh hsg
      have hT := t101_sound t i ht hl c1
      have hAl : (slice t i.toNat (t0 t i).toNat).length = (t0 t i).toNat - i.toNat := slice_len (by omega) e2
      have cp : ∀ o' : Buf, t6 16777216 t i (t0 t i) o' = o' ++ slice t i.toNat (t0 t i).toNat :=
        fun o' => t6_eq _ t _ _ _ ht e2 (by omega) (by omega)
      have IH := fun (e d' : UInt64) (s' : Buf) (q' : UInt64) (o' : Buf) (cs' : List Nat) =>
        t95_sound n t e d' s' q' o' cs' f ht
      have push : ∀ x : UInt64, Rep (t70 3 s d x) (d + 1) (x.toNat :: cs) ∧ (t70 3 s d x).length ≤ (t0 t i).toNat + 1 ∧
          bget (t70 3 s d x) 0 = 0 := fun x => by
        rw [s31_3]
        obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) x
        exact ⟨r1, by omega, r3 h0⟩
      have hdE : ((t.drop (t0 t i).toNat).head? = some 55) = (bget t (t0 t i) = 55) := by
        rw [List.head?_drop, BufL.bget_eq_getD, List.getD_eq_getElem?_getD]
        cases t[(t0 t i).toNat]? with
        | none => simp
        | some b => simp
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      rw [e3]
      simp only [Option.bind_some, hdE]
      by_cases k55 : bget t E = 55
      · -- a `.`
        have hEl : E.toNat < t.length := bget_pos k55 (by decide)
        have hE1 : (E + 1).toNat = E.toNat + 1 := add1 (by omega)
        simp only [ite_true, k55] at hne ⊢
        by_cases q3 : q &&& 3 = 1
        · simp only [bT q3, ite_true] at hne; exact absurd rfl hne
        have q1' : q ≠ 1 := by rintro rfl; exact q3 (by decide)
        have q5' : q ≠ 5 := by rintro rfl; exact q3 (by decide)
        rw [ite_eq_right (by rw [PipeSpec.tn1, PipeSpec.tn5]; simp [q1', q5'])]
        simp only [bF q3, Bool.false_eq_true, ite_false] at hne ⊢
        by_cases hlt2 : E + 1 < bsize t
        case neg => rw [ite_eq_right hlt2] at hne; exact absurd rfl hne
        rw [ite_eq_left hlt2] at hne ⊢
        have hl2 := (lt_bsize ht).1 hlt2
        have c2 : t0 t (E + 1) ≠ 0 := by intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
        simp only [bF c2, Bool.false_eq_true, ite_false] at hne ⊢
        have c3 : t99 t (E + 1) (t0 t (E + 1)) ≠ 0 := by
          intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
        simp only [bF c3, Bool.false_eq_true, ite_false] at hne ⊢
        have hm := t99_sound t (E + 1) ht hl2 c2 c3
        obtain ⟨u1, u2, u3, -, -⟩ := tok_at t (E + 1) ht hl2 c2
        have htl : (t.drop E.toNat).tail = t.drop (E + 1).toNat := by rw [hE1, List.tail_drop]
        have hk29 : ∀ k, mtag (slice t (E + 1).toNat (t0 t (E + 1)).toNat) = some k → k.toNat ≤ 29 := fun k hk => by
          unfold mtag at hk
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
          have : ∀ e ∈ methods, e.2.toNat ≤ 29 := by decide
          exact this e (List.mem_of_find?_eq_some he)
        have hk := hk29 _ hm
        generalize hG : t0 t (E + 1) = G at *
        generalize hM : t99 t (E + 1) G = M at *
        rw [htl]
        simp only [named, u3, Option.bind_some, hm]
        by_cases k3 : bget t i = 3
        · -- `UInt64.op`
          have hA3 : A = [3] := (single_iff hh hsg (by decide) (by decide)).2 k3
          simp only [bT k3, ite_true, hA3] at hne ⊢
          have hm3 : (M + 3).toNat = M.toNat + 3 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
          obtain ⟨p1, p2, p3⟩ := push (M + 3)
          rw [hm3] at p1
          obtain ⟨out, g1, g2, g3⟩ := IH G (d + 1) _ 5 (bpush (bpush o 6) 6) _ u2 p1 p3 (by omega) (fun e => absurd e (by decide)) (by rw [ite_eq_right (by decide)]; omega) hne
          rw [ite_eq_right (by decide)] at g3
          exact ⟨[6, 6] ++ out, by rw [show (5 : UInt64).toNat = 5 from rfl] at g1; simp only [Option.bind_some, g1, Option.map_some], by rw [g2]; simp [bpush],
            by simp at g3 ⊢; omega⟩
        have hA3 : ¬ A = [3] := fun e => k3 ((single_iff hh hsg (by decide) (by decide)).1 e)
        simp only [bF k3, Bool.false_eq_true, ite_false] at hne; exact absurd rfl hne
      simp only [bF k55, Bool.false_eq_true, ite_false, k55] at hne ⊢
      generalize hKK : t31 t i E = K at *
      generalize hUU : t93 (bget t i) q = U at *
      simp only [← hK, ← hU]
      simp only [PipeSpec.tn0, PipeSpec.tn1, PipeSpec.tn2, PipeSpec.tn3, PipeSpec.tn4, beq_iff_eq, cp, q1] at hne ⊢
      have IH := IH E
      -- an operand that ends: the next state
      have aft : ∀ (d' : UInt64) (cs' : List Nat), Rep s d' cs' → (if bget s d' < 3 then (1 : UInt64) else 6).toNat = after cs' ∧
          ((if bget s d' < 3 then (1 : UInt64) else 6) = 6 → 3 ≤ (bget s d').toNat) := fun d' cs' hr' =>
        ⟨after_eq hr', fun e => by
          by_cases h : bget s d' < 3
          · rw [ite_eq_left h] at e; exact absurd e (by decide)
          · rw [UInt64.lt_iff_toNat_lt] at h; simp at h; exact h⟩
      have one : ∀ x : UInt64, (if x = 6 then 1 else 0) ≤ 1 := fun x => by split <;> omega
      have sixteen : ∀ x : UInt64, (if x = 6 then 16 else 0) ≤ 16 := fun x => by split <;> omega
      by_cases k0 : K = 0
      · -- an atom
        simp only [ite_eq_left k0] at hne ⊢
        obtain ⟨a1, a2⟩ := aft d cs hr
        generalize (if bget s d < 3 then (1 : UInt64) else 6) = Q at *
        have := one Q; have := sixteen Q
        have h00 : t101 t i E ≠ 0 := by
          intro e'; simp only [e', show ¬ ((0 : UInt64) = 2) by decide, show (0 : UInt64) < 2 by decide, ite_true, ite_false] at hne
          exact hne rfl
        rcases hT h00 with ⟨x2, f1⟩ | ⟨k, f1, ⟨x1, -⟩ | ⟨x2, f2, f3, f4, f5, f6⟩⟩
        · -- no `max` or `min`
          simp only [x2, f1, ite_true] at hne ⊢
          obtain ⟨out, g1, g2, g3⟩ := IH d s Q (o ++ A) cs e2 hr h0 (by omega) a2 (by omega) hne
          exact ⟨A ++ out, by rw [a1] at g1; rw [g1]; rfl, by rw [g2]; simp, by simp; omega⟩
        · simp only [x1, show ¬ ((1 : UInt64) = 2) by decide, show (1 : UInt64) < 2 by decide, ite_true, ite_false] at hne
          exact absurd rfl hne
        · have x3 : ¬ t101 t i E = 2 := by intro e; rw [e] at x2; exact absurd x2 (by decide)
          have x4 : ¬ t101 t i E < 2 := by
            rw [UInt64.lt_iff_toNat_lt] at x2 ⊢; omega
          simp only [ite_eq_right x3, ite_eq_right x4, f1] at hne ⊢
          by_cases q3 : q &&& 3 = 1
          · rw [ite_eq_left q3] at hne; exact absurd rfl hne
          rw [ite_eq_right q3] at hne ⊢
          have q1' : q ≠ 1 := by rintro rfl; exact q3 (by decide)
          have q5' : q ≠ 5 := by rintro rfl; exact q3 (by decide)
          rw [ite_eq_right (by rw [PipeSpec.tn5]; simp [q1', q5']), f6]
          rw [t102_eq t E (t0 t E) (t101 t i E) _ k o ht f3 f4 f5 f2] at hne ⊢
          obtain ⟨out, g1, g2, g3⟩ := t95_sound n t (t101 t i E) d s Q _ cs f ht f5 hr h0 (by omega) a2 (by omega) hne
          refine ⟨sel k (slice t E.toNat (t0 t E).toNat) (slice t (t0 t E).toNat (t101 t i E).toNat) ++ out, by
            rw [a1] at g1; simp only [Option.bind_some, g1, Option.map_some], by rw [g2]; simp, ?_⟩
          have s1 := slice_len (t := t) (i := E.toNat) (e := (t0 t E).toNat) (by omega) (by omega)
          have s2 := slice_len (t := t) (i := (t0 t E).toNat) (e := (t101 t i E).toNat) (by omega) f5
          have s3 : (sel k (slice t E.toNat (t0 t E).toNat) (slice t (t0 t E).toNat (t101 t i E).toNat)).length =
              6 + 2 * ((t101 t i E).toNat - E.toNat) := by
            unfold sel; split <;> simp [s1, s2] <;> omega
          rw [List.length_append, s3]; omega
      simp only [ite_eq_right k0] at hne ⊢
      by_cases k2 : K = 2
      · -- `(`
        simp only [ite_eq_left k2] at hne ⊢
        obtain ⟨p1, p2, p3⟩ := push 0
        obtain ⟨out, g1, g2, g3⟩ := IH (d + 1) _ 0 (o ++ A) _ e2 p1 p3 p2 (fun e => absurd e (by decide)) (by rw [ite_eq_right (by decide)]; omega) hne
        rw [ite_eq_right (by decide)] at g3
        exact ⟨A ++ out, by rw [show (0 : UInt64).toNat = 0 from rfl] at g1; rw [g1]; rfl, by rw [g2]; simp,
          by simp at g3 ⊢; omega⟩
      simp only [ite_eq_right k2] at hne ⊢
      by_cases u4 : U = 4
      · rw [ite_eq_left u4] at hne; exact absurd rfl hne
      simp only [ite_eq_right u4] at hne ⊢
      by_cases u1 : U = 1
      · -- the prefix operator `-`
        subst u1
        simp only [show ((1 : UInt64) - 1 < 2) by decide, show (5 : UInt64) - 1 = 4 by decide, ite_true, true_or] at hne ⊢
        obtain ⟨p1, p2, p3⟩ := push 1
        obtain ⟨out, g1, g2, g3⟩ := IH (d + 1) _ 4 (bpush o 6) _ e2 p1 p3 p2 (fun e => absurd e (by decide)) (by rw [ite_eq_right (by decide)]; omega) hne
        rw [ite_eq_right (by decide)] at g3
        exact ⟨[6] ++ out, by simp only [UInt64.reduceToNat] at g1 ⊢; rw [g1]; rfl, by rw [g2]; simp [bpush],
          by simp at g3 ⊢; omega⟩
      by_cases u2 : U = 2
      · -- `~~~`
        subst u2
        simp only [show ((2 : UInt64) - 1 < 2) by decide, show (5 : UInt64) - 2 = 3 by decide, ite_true, or_true] at hne ⊢
        obtain ⟨p1, p2, p3⟩ := push 2
        obtain ⟨out, g1, g2, g3⟩ := IH (d + 1) _ 3 (bpush o 6) _ e2 p1 p3 p2 (fun e => absurd e (by decide)) (by rw [ite_eq_right (by decide)]; omega) hne
        rw [ite_eq_right (by decide)] at g3
        exact ⟨[6] ++ out, by simp only [UInt64.reduceToNat] at g1 ⊢; rw [g1]; rfl, by rw [g2]; simp [bpush],
          by simp at g3 ⊢; omega⟩
      have u12 : ¬ U - 1 < 2 := fun h => by
        have h1 : (U - 1).toNat < 2 := h
        have : (U - 1).toNat = 0 ∨ (U - 1).toNat = 1 := by omega
        rcases this with h | h
        · exact u1 (by rw [← UInt64.sub_add_cancel U 1, show U - 1 = 0 from UInt64.toNat_inj.1 h]; rfl)
        · exact u2 (by rw [← UInt64.sub_add_cancel U 1, show U - 1 = 1 from UInt64.toNat_inj.1 h]; rfl)
      simp only [u1, u2, u12, or_self, ite_false] at hne ⊢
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
        obtain ⟨a1, a2⟩ := aft (d1 - 1) _ (rep_dec p2 d0)
        generalize (if bget s (d1 - 1) < 3 then (1 : UInt64) else 6) = Q at *
        have := one Q; have := sixteen Q
        obtain ⟨out, g1, g2, g3⟩ := IH (d1 - 1) s Q (o1 ++ A) _ e2 (rep_dec p2 d0) h0 (by omega) a2 (by omega) hne
        refine ⟨((pop (U.toNat == 3) cs).1 ++ A) ++ out, by rw [a1] at g1; rw [g1]; rfl, by rw [g2, p1]; simp, ?_⟩
        simp at g3 ⊢; omega
      · -- any other token
        simp only [ite_eq_right k3] at hne ⊢
        generalize t94 16777216 s d U o = P at *
        obtain ⟨d1, o1⟩ := P
        simp only at hne p1 p2 ⊢
        have ne6 : (if U = 3 then (2 : UInt64) else 0) ≠ 6 := by split <;> decide
        obtain ⟨out, g1, g2, g3⟩ := IH d1 s (if U = 3 then 2 else 0) (o1 ++ A) _ e2 p2 h0 (by omega) (fun e => absurd e ne6)
          (by rw [ite_eq_right ne6]; omega) hne
        rw [ite_eq_right ne6] at g3
        have eq : (if U = 3 then (2 : UInt64) else 0).toNat = if U = 3 then 2 else 0 := by split <;> rfl
        rw [eq] at g1
        refine ⟨((pop (U.toNat == 3) cs).1 ++ A) ++ out, by rw [g1]; rfl, by rw [g2, p1]; simp, ?_⟩
        simp at g3 ⊢; omega
    · -- the end of the text
      have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t95, t104, bF hq6, Bool.false_eq_true, ite_false, ite_eq_right hlt] at hne ⊢
      rw [hiE, List.drop_length, ite_eq_left rfl]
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

/-! ### is there an operator form: t96 -/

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
      have hT := t101_sound t i ht hl c1
      generalize slice t i.toNat (t0 t i).toNat = A at *
      have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ bget t i = x) := fun x a b => single_iff hh hsg a b
      rw [drop_cons' hl] at e3 ⊢
      simp only [noOp, e3]
      by_cases k54 : bget t i = 54
      · rw [ite_eq_left (bT k54), (sA 54 (by decide) (by decide)).2 k54]
        exact ⟨fun h => absurd h (by decide), fun _ => by simp⟩
      rw [ite_eq_right (bN k54), show (A != [54]) = true by simp [sA 54 (by decide) (by decide), k54], Bool.true_and]
      by_cases k55 : bget t i = 55
      · rw [ite_eq_left (bT k55), (sA 55 (by decide) (by decide)).2 k55]
        exact ⟨fun h => absurd h (by decide), fun _ => by simp⟩
      rw [ite_eq_right (bN k55), show (A != [55]) = true by simp [sA 55 (by decide) (by decide), k55], Bool.true_and]
      by_cases k11 : bget t i = 11
      · rw [ite_eq_left (bT k11)]
        have hc := hc k11
        rw [show fn A = none by rw [(sA 11 (by decide) (by decide)).2 k11]; decide, Option.isNone_none, Bool.true_or, Bool.and_true]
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
        by_cases h00 : t101 t i (t0 t i) = 0
        · rw [ite_eq_left (bT h00)]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rw [ite_eq_right (bN h00)]
        rcases hT h00 with ⟨x2, f1⟩ | ⟨k, f1, ⟨x1, f2⟩ | ⟨x2, -, -, -, -, f6⟩⟩
        · rw [x2, ite_eq_right (by decide), f1, Option.isNone_none, Bool.true_or, Bool.true_and]; exact IH
        · rw [x1, ite_eq_right (by decide), f2, Option.isNone_none, Bool.or_true, Bool.true_and]; exact IH
        · rw [ite_eq_left x2, f1, f6]; exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    · rw [ite_eq_right hlt]
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noOp]

/-- **the pass meets its specification** -/
theorem t97_sound (t : Buf) (ht : t.length < 16777216) (h : t97 t ≠ []) :
    ops t = some (t97 t) ∧ (t97 t).length < 16777216 := by
  have h96 := t96_sound 16777216 (t.length + 1) t 0 0 [] ht (by simp) (by simp) (.inl ⟨rfl, rfl⟩)
  simp only [UInt64.toNat_zero, List.drop_zero] at h96
  unfold t97 at h ⊢
  simp only at h ⊢
  unfold ops
  by_cases h1 : t96 16777216 t 0 0 = 1
  · rw [ite_eq_left (bT h1)] at h ⊢
    rw [h96.1 h1]; exact ⟨rfl, ht⟩
  rw [ite_eq_right (bN h1)] at h ⊢
  by_cases h2 : t96 16777216 t 0 0 = 2
  · rw [ite_eq_left (bT h2)] at h ⊢
    rw [h96.2 h2]
    by_cases hlt : bsize (t95 33554432 t 0 0 (bpush bnew 0) 0 bnew) < 16777216
    · rw [ite_eq_left hlt] at h ⊢
      obtain ⟨out, g1, g2, g3⟩ := t95_sound 33554432 t 0 0 (bpush bnew 0) 0 bnew [0] (2 * t.length + 2) ht (by simp) rep0 rfl
        (by simp [bpush, bnew]) (by decide) (by simp) h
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

/-- the frame writes only words it reads -/
theorem frame_mem : ∀ (f : Nat) (ts : List UInt64) (ph : Nat) (st : List (List UInt64)) (b : List UInt64), frame f ts ph st = some b → ∀ w ∈ b, w ∈ ts
  | 0, _, _, _, _, h => by cases h
  | _ + 1, [], _, _, _, h => by simp only [frame] at h; cases h; simp
  | f + 1, k :: r, ph, st, b, h => by
    have R : ∀ {ph st}, frame f r ph st = some b → ∀ w ∈ b, w ∈ k :: r := fun h w hw => List.mem_cons_of_mem _ (frame_mem f _ _ _ _ h w hw)
    have T : ∀ {n r' ph st}, splitTok r = some (n, r') → frame f r' ph st = some b → ∀ w ∈ b, w ∈ k :: r := fun e h w hw =>
      List.mem_cons_of_mem _ (by rw [splitTok_app e]; exact List.mem_append_right _ (frame_mem f _ _ _ _ h w hw))
    simp only [frame] at h
    split at h
    · split at h
      · split at h
        · rename_i e; exact T e h
        · cases h
      · cases h
    split at h
    · split at h
      · exact R h
      split at h
      · exact R h
      · cases h
    split at h
    · split at h
      · rename_i e; split at h
        · exact T e h
        · cases h
      · cases h
    split at h
    · split at h
      · split at h
        · split at h
          · exact R h
          · cases h
        · exact R h
      · cases h
    split at h
    · cases h
    split at h
    · rename_i a r' e
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      intro w hw; rw [splitTok_app e]
      rcases List.mem_append.1 hw with hw | hw
      · exact List.mem_append_left _ hw
      · exact List.mem_append_right _ (frame_mem f _ _ _ _ h1 w hw)
    · cases h
/-- **the scope frame, the operator forms, then `t128`, meet `dsM`** (the fuel-loop steps after it and `t10_sound`:
WildSound.lean) -/
theorem t50_sound (t : Buf) (ht : t.length < 16777216) (hB : DotSpec.By t) (h : t50 t ≠ []) : dsM t = some (t50 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  have te : t128 [] = [] := by decide
  have tb : t430 [] = [] := by decide
  have tl : t309 [] = [] := by decide
  have tk : t446 [] = [] := by decide
  unfold t50 at h ⊢
  rw [ite_eq_left hb] at h ⊢
  unfold dsM
  by_cases h19 : t19 16777216 t 0 = 1
  · rw [ite_eq_left (bT h19)] at h ⊢
    have := t19_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h19 0 (.inl rfl) []
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [this, Option.bind_some]
    have hq := PrjSpec.t352_sound t ht hB (by intro e; rw [e, show C.t97 [] = [] from by decide, tl, tk, tb, te] at h; exact h rfl)
    rw [← Option.bind_assoc, hq.1, Option.bind_some]
    have ho := OpSpec.t97_sound _ hq.2 (by intro e; rw [e, tl, tk, tb, te] at h; exact h rfl)
    rw [ho.1, Option.bind_some]
    have hc := LstSpec.t309_sound _ ho.2 (by intro e; rw [e, tk, tb, te] at h; exact h rfl)
    rw [hc.1, Option.bind_some]
    have hk := BldSpec.t446_sound _ hc.2 (by intro e; rw [e, tb, te] at h; exact h rfl)
    rw [hk.1, Option.bind_some]
    have hb := BldSpec.t430_sound _ hk.2 (by intro e; rw [e, te] at h; exact h rfl)
    rw [hb.1, Option.bind_some]
    exact t128_sound _ hb.2 h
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
    have hq := PrjSpec.t352_sound body (by omega) (fun w hw => hB w (frame_mem _ _ _ _ _ g1 w hw)) (by intro e; rw [e, show C.t97 [] = [] from by decide, tl, tk, tb, te] at h; exact h rfl)
    rw [← Option.bind_assoc, hq.1, Option.bind_some]
    have ho := OpSpec.t97_sound _ hq.2 (by intro e; rw [e, tl, tk, tb, te] at h; exact h rfl)
    rw [ho.1, Option.bind_some]
    have hc := LstSpec.t309_sound _ ho.2 (by intro e; rw [e, tk, tb, te] at h; exact h rfl)
    rw [hc.1, Option.bind_some]
    have hk := BldSpec.t446_sound _ hc.2 (by intro e; rw [e, tb, te] at h; exact h rfl)
    rw [hk.1, Option.bind_some]
    have hb := BldSpec.t430_sound _ hk.2 (by intro e; rw [e, te] at h; exact h rfl)
    rw [hb.1, Option.bind_some]
    exact t128_sound _ hb.2 h
  · rw [ite_eq_right (bN h192)] at h; exact absurd rfl h

end DsSpec
