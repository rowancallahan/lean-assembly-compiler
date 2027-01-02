/- Nano/Lexer/BldTok: the building stage gives whole tokens (`bld_tokWF`). -/
import Nano.Lexer.LstTok
import Nano.Lexer.BldLen
-- Lean 4.37 would decide `∀ c ∈ list` over all 2^64 numbers (`UInt64.instDecidableForall`): the list's elements first
attribute [local instance 2000] List.decidableBAll
namespace BldSpec
open DsSpec FunSpec CtrSpec NanoMain LstSpec ParSpec

theorem tokG_frag {l : W} (h : TokLG l) : FragG l := by
  induction h with
  | nil => exact fg_nil
  | kw t h5 h14 hk _ ih => exact fun r hr => .kw t h5 h14 hk (ih r hr)
  | num bs h8 hb _ ih => exact fun r hr => by rw [List.append_assoc]; exact .num bs h8 hb (ih r hr)
  | id nm hn hb _ ih => exact fun r hr => by simpa using TokLQ.id nm hn hb (ih r hr)
  | pp t hk _ ih => exact fun r hr => .pp t hk (ih r hr)
  | op t ho => cases ho
  | cm t l u _ ih => exact fun r hr => .cm t l u (ih r hr)
  | fn t hb l u _ ih => exact fun r hr => .fn t hb l u (ih r hr)
  | cn t hc hk _ ih => exact fun r hr => .cn t hc hk (ih r hr)
theorem frag_tok {l : W} (h : FragG l) : TokLG l := by simpa using h [] .nil

theorem fO : FragG O := fg_nm 113 (by decide)
theorem fP : FragG P := fg_nm 112 (by decide)
theorem fV : FragG V := fg_nm 118 (by decide)
theorem fA : FragG APP := fg_nm 97 (by decide)
theorem fI : FragG API := fg_nm 106 (by decide)
theorem fK : FragG CAI := fg_nm 108 (by decide)
theorem fT : FragG CAT := fg_nm 107 (by decide)
theorem fN : FragG NIL := fg_nm 101 (by decide)

/-- a part put together from whole tokens -/
macro "frag" : tactic => `(tactic| (repeat' first | with_reducible apply fg_app | assumption | exact fO | exact fP | exact fV | exact fA | exact fI | exact fK | exact fT | exact fN | exact fg_ZERO | exact fg_ONE | exact fg_MATCH | exact fg_WITH | exact fg_kws _ (by decide)))

theorem nm_suf {c : UInt64} {r : W} (h : (nm c).isPrefixOf r = true) : Suf r (r.drop 6) := by
  obtain ⟨r', rfl⟩ := List.isPrefixOf_iff_prefix.1 h
  exact .step (a := nm c) (by simp [nm, splitTok, identTok]) (.refl _)

theorem close_suf : ∀ (f : Nat) (ts r : W) (d : Nat), PrjSpec.close f ts d = some r → Suf ts (7 :: r)
  | 0, _, _, _, h => by simp [PrjSpec.close] at h
  | f + 1, ts, r, d, h => by
    simp only [PrjSpec.close] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · exact .step e (close_suf _ _ _ _ h)
    split at h
    · rename_i a7
      split at h
      · cases h; rw [splitTok_app e, a7]; exact .refl _
      · exact .step e (close_suf _ _ _ _ h)
    · exact .step e (close_suf _ _ _ _ h)

theorem nameB {ts a r : W} (ht : TokLG ts) (h : splitTok ts = some (a, r)) (h14 : a.head? = some 14) : ∃ m : W, m ≠ [] ∧ NmB m ∧ a = 14 :: m.flatMap (fun c => [1, c]) ++ [0] := by
  cases ht with
  | nil => simp [splitTok] at h
  | id nm hn hb _ =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some] at h; cases h
    exact ⟨nm, hn, hb, by simp⟩
  | num bs h8 _ _ =>
    simp only [List.cons_append, splitTok, ite_true] at h; split at h
    · cases h; simp at h14
    · cases h
  | kw t h5 hf => simp only [splitTok, h5, hf, ite_false] at h; cases h; simp at h14; exact absurd h14 hf
  | pp t hk => rcases hk with rfl | rfl <;> (simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14)
  | op t ho => cases ho
  | cn t _ hk => rcases hk with rfl | rfl <;> (simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14)
  | cm t l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp only [splitTok, n5, n14, ite_false] at h; cases h; simp at h14; exact absurd h14 n14
  | fn t _ l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp only [splitTok, n5, n14, ite_false] at h; cases h; simp at h14; exact absurd h14 n14

theorem flat_take : ∀ (k : Nat) (m : W), (m.flatMap (fun c => [1, c])).take (2 * k) = (m.take k).flatMap (fun c => [1, c])
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | k + 1, c :: m => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp [flat_take k m]
theorem flat_len (m : W) : (m.flatMap (fun c => [1, c])).length = 2 * m.length := by induction m with | nil => rfl | cons c m ih => simp [ih]; omega

/-- `w` of `w.toUInt8` is a name -/
theorem toU8_tok {ts a r u : W} (ht : TokLG ts) (h : splitTok ts = some (a, r)) (hu : toU8 a = some u) : FragG u := by
  unfold toU8 at hu; dsimp only at hu
  split at hu
  case isFalse => cases hu
  rename_i c; cases hu
  obtain ⟨c1, -, c3, c4⟩ := c
  obtain ⟨m, hm, hb, rfl⟩ := nameB ht h c1
  have l : (14 :: m.flatMap (fun c => [1, c]) ++ [0]).length = 2 * m.length + 2 := by rw [List.length_append, List.length_cons, flat_len]; rfl
  rw [l] at c3 c4 ⊢
  have e : (14 :: m.flatMap (fun c => [1, c]) ++ [0]).take (2 * m.length + 2 - 17) = 14 :: (m.take (m.length - 8)).flatMap (fun c => [1, c]) := by
    rw [show 2 * m.length + 2 - 17 = 2 * (m.length - 8) + 1 by omega, List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by rw [flat_len]; omega), flat_take]
  rw [e] at c4 ⊢
  have R : ∀ q ∈ ([] : W) :: preW.map (·.map UInt8.toUInt64), RES.contains (14 :: q.flatMap (fun c => [1, c]) ++ [0]) = true := by decide
  have no : m.take (m.length - 8) ∉ ([] : W) :: preW.map (·.map UInt8.toUInt64) := fun q => by rw [R _ q] at c4; cases c4
  have n0 : m.take (m.length - 8) ≠ [] := fun q => no (by rw [q]; simp)
  intro r hr
  have := TokLQ.id (b := true) (o := false) (c := true) (m.take (m.length - 8)) n0 ⟨fun c hc => hb.1 c (List.mem_of_mem_take hc), fun q => no (List.mem_cons_of_mem _ q)⟩ hr
  simpa using this

theorem sl_eq (a : W) (k : Nat) : BldSpec.sl a k = LstSpec.sl a k := rfl

theorem simple_tok {ts w r : W} (ht : TokLG ts) (h : simple ts = some (w, r)) : FragG w ∧ Suf ts r := by
  unfold simple at h
  obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hr, ha⟩ := splitQ ht e
  have s1 : Suf ts r1 := .step e (.refl _)
  dsimp only at h
  split at h
  · cases h; exact ⟨ha, s1⟩
  split at h
  · rename_i u hu; cases h; exact ⟨toU8_tok ht e hu, s1⟩
  split at h
  · rename_i q
    obtain ⟨r2, hc, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have s2 := close_suf _ _ _ _ hc
    exact ⟨sl_fg hr (q.2.elim nm_suf nm_suf) s2, (s1.trans s2).trans (Suf.one (k := 7) rfl (by decide) (by decide))⟩
  · cases h

theorem elems_tok : ∀ (f : Nat) (ts w r : W), TokLG ts → elems f ts = some (w, r) → FragG w ∧ Suf ts r
  | 0, _, _, _, _, h => by simp [elems] at h
  | f + 1, ts, w, r, ht, h => by
    simp only [elems] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ha, s1⟩ := simple_tok ht e
    have k7 : FragG [7] := fg_kws _ (by decide)
    dsimp only at h
    split at h
    · rename_i q; cases h; exact ⟨fg_app ha k7, s1.trans (Suf.one q (by decide) (by decide))⟩
    split at h
    · rename_i q
      obtain ⟨⟨w', r'⟩, h', h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have s2 := s1.trans (Suf.one q (by decide) (by decide))
      obtain ⟨i1, i2⟩ := elems_tok f _ _ _ (s2.tok ht).1 h'
      exact ⟨fg_app (fg_app ha k7) i1, s2.trans i2⟩
    · cases h

theorem puts_tok : ∀ (f : Nat) (ts : W) (d : Nat), FragG (puts f ts d)
  | 0, _, _ => fg_nil
  | f + 1, ts, d => by
    simp only [puts]
    split
    · exact fg_nil
    · split
      · exact fg_nil
      · refine fg_app ?_ (puts_tok f _ _)
        split
        · exact fg_kws _ (by decide)
        · exact fg_nil

theorem upto_tok {k : UInt64} {f : Nat} {ts w r : W} {d : Nat} (ht : TokLG ts) (h : upto k f ts d = some (w, r)) : FragG w ∧ Suf ts r := by
  have s := upto_suf _ _ _ _ _ _ h
  obtain ⟨-, w', e, hw⟩ := s.tok ht
  have := up_app _ _ _ _ _ _ h
  rw [this] at e
  exact ⟨by rw [List.append_cancel_right e]; exact hw, s⟩

/-- whole tokens without `::` and `++` -/
theorem noCons_tok : ∀ (f : Nat) (ts : W), ts.length < f → TokLG ts → has 0 f ts = false → TokLF ts
  | 0, _, h, _, _ => by omega
  | f + 1, ts, hf, ht, h => by
    have IH : ∀ {a r : W}, splitTok ts = some (a, r) → a ≠ [86] ∧ a ≠ [87] ∧ (TokLG r → TokLF r) := by
      intro a r e
      have l := LstSpec.sp e
      simp only [has] at h
      rw [ite_eq_right (by omega), e] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      exact ⟨h.1.1.1.1, h.1.1.1.2, fun hr => noCons_tok f r (by omega) hr h.2⟩
    cases ht with
    | nil => exact .nil
    | kw t h5 hf' hk h0 => exact .kw t h5 hf' hk ((IH (a := [t]) (by simp [splitTok, h5, hf'])).2.2 h0)
    | @num r bs h8 hb h0 =>
      have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      exact .num bs h8 hb ((IH (a := 5 :: bs) (by
        simp only [List.cons_append, splitTok, ite_true, List.length_append, h8]
        rw [ite_eq_left (by omega)]; simp only [e1, e2])).2.2 h0)
    | @id r nm hn hb h0 =>
      exact .id nm hn hb ((IH (a := 14 :: (nm.flatMap (fun c => [1, c]) ++ [0])) (by
        simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some])).2.2 h0)
    | pp t hk h0 => exact .pp t hk ((IH (a := [t]) (by rcases hk with rfl | rfl <;> simp [splitTok])).2.2 h0)
    | op t ho => cases ho
    | cm t l u h0 =>
      have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
      have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
      exact .cm t l u ((IH (a := [t]) (by simp [splitTok, n5, n14])).2.2 h0)
    | fn t hb l u h0 =>
      have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
      have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
      exact .fn t hb l u ((IH (a := [t]) (by simp [splitTok, n5, n14])).2.2 h0)
    | cn t _ ht h0 =>
      rcases ht with rfl | rfl
      · exact absurd rfl (IH (a := [86]) (r := _) (by simp [splitTok]; rfl)).1
      · exact absurd rfl (IH (a := [87]) (r := _) (by simp [splitTok]; rfl)).2.1


set_option maxHeartbeats 2000000 in
/-- **the rewrite gives whole tokens** -/
theorem tr_tok {cx : Cx} : ∀ (f m : Nat) (z : UInt64) (q p ts w r : W), TokLG ts → FragG q → FragG p → tr cx f m z q p ts = some (w, r) → FragG w ∧ Suf ts r ∧ (m = 2 → z ≠ 0 → r.head? = some z)
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [tr] at h
  | f + 1, m, z, q, p, ts, w, r, ht, hq, hp, h => by
    -- a call on a later part of the text
    have IH : ∀ {m z q p ts' w r}, Suf ts ts' → FragG q → FragG p → tr cx f m z q p ts' = some (w, r) → FragG w ∧ Suf ts r ∧ (m = 2 → z ≠ 0 → r.head? = some z) := by
      intro m z q p ts' w r h1 h2 h3 h4
      obtain ⟨i1, i2, i3⟩ := tr_tok f m z q p ts' w r (h1.tok ht).1 h2 h3 h4
      exact ⟨i1, h1.trans i2, i3⟩
    have n : FragG [] := fg_nil
    have L0 : FragG [LET] := fg_kws _ (by decide)
    have U0 : FragG [PUT] := fg_kws _ (by decide)
    have x1 : FragG [1] := fg_kws _ (by decide)
    have ne : ∀ {r : W} {k : UInt64} {c : Prop}, ¬ (r.head? ≠ some k ∨ c) → r.head? = some k := fun h => Classical.not_not.1 (fun c => h (.inl c))
    have nn : ∀ {r : W} {k : UInt64}, ¬ (r.head? ≠ some k) → r.head? = some k := fun h => Classical.not_not.1 h
    have tl : ∀ {r : W} {k : UInt64}, Suf ts r → r.head? = some k → k ≠ 5 → k ≠ 14 → Suf ts r.tail := fun h1 h2 h3 h4 => h1.trans (Suf.one h2 h3 h4)
    by_cases m4 : m = 4
    · subst m4
      simp only [tr] at h
      split at h
      · cases h
      obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u1, u2⟩ := upto_tok ht e
      dsimp only at h
      split at h
      · cases h
      rename_i q1
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH (tl u2 (ne q1) (by decide) (by decide)) fO n e2
      dsimp only at h
      split at h
      · obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i3, i4, -⟩ := IH i2 n n e3
        cases h
        exact ⟨by frag, i4, fun c => absurd c (by decide)⟩
      · cases h
        exact ⟨by frag, i2, fun c => absurd c (by decide)⟩
    by_cases m8 : m = 8
    · subst m8
      simp only [tr] at h
      split at h
      · rename_i q1
        have s1 : Suf ts (ts.drop 7) := by
          have := (Suf.one q1.1 (by decide) (by decide)).trans (nm_suf q1.2)
          rwa [List.drop_tail] at this
        obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH s1 n n e
        dsimp only at h
        split at h
        · rename_i q2
          cases h
          exact ⟨by frag, tl i2 q2 (by decide) (by decide), fun c => absurd c (by decide)⟩
        · cases h
      · obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i1, i2⟩ := simple_tok ht e
        cases h
        exact ⟨by frag, i2, fun c => absurd c (by decide)⟩
    by_cases m5 : m = 5
    · subst m5
      simp only [tr] at h
      obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH (.refl _) hq n e
      dsimp only at h
      split at h
      · rename_i q1
        cases h
        exact ⟨i1, tl i2 q1 (by decide) (by decide), fun c => absurd c (by decide)⟩
      split at h
      · rename_i q1
        obtain ⟨⟨w2, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i3, i4, -⟩ := IH (tl i2 q1 (by decide) (by decide)) hq n e2
        cases h
        exact ⟨fg_app i1 i3, i4, fun c => absurd c (by decide)⟩
      · cases h
    rw [tr.eq_5 _ _ _ _ _ _ _ m4 m8 m5] at h
    by_cases m1 : m = 1 ∨ m = 7
    · -- one step
      rw [ite_eq_left m1] at h
      have m2 : ∀ {c : Prop}, m = 2 → c := fun e => by omega
      obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hr, ha⟩ := splitQ ht e
      have ha : FragG a := ha
      have s1 : Suf ts r1 := .step e (.refl _)
      dsimp only at h
      split at h
      · split at h
        · rename_i q1; cases h; exact ⟨hq, tl s1 q1 (by decide) (by decide), m2⟩
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨i1, i2⟩ := elems_tok _ _ _ _ hr e2
          have pu := puts_tok (r1.length + 1) r1 0
          cases h
          exact ⟨by frag, s1.trans i2, m2⟩
      split at h
      · split at h
        · rename_i q1
          obtain ⟨r2, hc, h⟩ := Option.map_eq_some_iff.1 h
          have s2 := close_suf _ _ _ _ hc
          have sf : FragG (BldSpec.sl (r1.drop 6) (r2.length + 1)) := sl_fg hr (nm_suf q1) s2
          cases h
          exact ⟨by frag, tl (s1.trans s2) (k := 7) rfl (by decide) (by decide), m2⟩
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨i1, i2, -⟩ := IH s1 hq n e2
          dsimp only at h
          split at h
          · rename_i q1; cases h; exact ⟨by frag, tl i2 q1 (by decide) (by decide), m2⟩
          · cases h
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, i3⟩ := IH s1 n n e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j1, j2, -⟩ := IH (tl i2 (i3 rfl (by decide)) (by decide) (by decide)) hq n e3
        dsimp only at h
        split at h
        · cases h
        rename_i q1
        obtain ⟨⟨w3, r4⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨k1, k2, -⟩ := IH (tl j2 (nn q1) (by decide) (by decide)) hq n e4
        dsimp only at h
        split at h
        · cases h
        cases h
        exact ⟨by frag, k2, m2⟩
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH s1 hq n e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, -⟩ := IH i2 n n e3
        cases h
        exact ⟨by frag, j2, m2⟩
      split at h
      · split at h
        · split at h
          · cases h
          obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨i1, i2, -⟩ := IH s1 n n e2
          cases h
          exact ⟨by frag, i2, m2⟩
        split at h
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨i1, i2, -⟩ := IH s1 n n e2
          cases h
          exact ⟨by frag, i2, m2⟩
        · cases h
          have : FragG (if a = cx.inp then API else APP) := by split; exact fI; exact fA
          exact ⟨by frag, s1, m2⟩
      · cases h
    rw [ite_eq_right m1] at h
    by_cases m2 : m = 2 ∨ m = 3
    · -- a condition, a number, or arguments
      rw [ite_eq_left m2] at h
      by_cases tn : ts = []
      · rw [ite_eq_left tn] at h
        split at h
        · rename_i q1; cases h; subst tn; exact ⟨n, .refl _, fun c d => by rcases q1 with q | q; omega; exact absurd q d⟩
        · cases h
      rw [ite_eq_right tn] at h
      obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hr, ha⟩ := splitQ ht e
      have ha : FragG a := ha
      have s1 : Suf ts r1 := .step e (.refl _)
      dsimp only at h
      split at h
      · rename_i q1; cases h
        exact ⟨n, .refl _, fun _ _ => by rw [splitTok_app e, q1.2]; rfl⟩
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH s1 n n e2
        dsimp only at h
        split at h
        · cases h
        rename_i q1
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, j3⟩ := IH (tl i2 (nn q1) (by decide) (by decide)) x1 n e3
        cases h
        exact ⟨by frag, j2, j3⟩
      split at h
      · split at h
        · rename_i q1
          obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨i1, i2, i3⟩ := IH (tl s1 q1 (by decide) (by decide)) x1 n e2
          cases h
          exact ⟨by frag, i2, i3⟩
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨i1, i2, -⟩ := IH (.refl _) (fg_kws [30, 31] (by decide)) n e2
          obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨j1, j2, j3⟩ := IH i2 x1 n e3
          cases h
          exact ⟨by frag, j2, j3⟩
      split at h
      · rename_i m3
        split at h
        · split at h
          · cases h
          obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨i1, i2, -⟩ := IH s1 x1 n e2
          cases h
          exact ⟨by frag, i2, fun c => by omega⟩
        · cases h; exact ⟨n, .refl _, fun c => by omega⟩
      rename_i m3
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH s1 n n e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, j3⟩ := IH i2 x1 n e3
        cases h
        exact ⟨by frag, j2, fun _ => j3 rfl⟩
      split at h
      · rename_i q1
        obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH (tl s1 q1.2.2 (by decide) (by decide)) ha n e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, j3⟩ := IH i2 x1 n e3
        cases h
        exact ⟨by frag, j2, fun _ => j3 rfl⟩
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i1, i2, i3⟩ := IH s1 (by split; exact x1; exact n) n e2
        cases h
        exact ⟨by frag, i2, fun _ => i3 rfl⟩
    -- a result or a sequence
    rw [ite_eq_right m2] at h
    have m2 : ∀ {c : Prop}, m = 2 → c := fun e => by omega
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, ha⟩ := splitQ ht e
    have s1 : Suf ts r1 := .step e (.refl _)
    dsimp only at h
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `let`
      obtain ⟨⟨pn, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u1, u2⟩ := upto_tok hr e2
      dsimp only at h
      split at h
      · cases h
      rename_i q1
      have s2 := tl (s1.trans u2) (ne q1) (by decide) (by decide)
      obtain ⟨⟨u, ee⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨y, v1⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
      have hy : FragG y := (splitQ (s2.tok ht).1 e4).2
      have s3 : Suf ts v1 := s2.trans (.step e4 (.refl _))
      dsimp only at h
      split at h
      · split at h
        · cases h
        obtain ⟨⟨w1, r3⟩, e5, h⟩ := Option.bind_eq_some_iff.1 h
        have sv : Suf ts (if y.head? = some 14 ∧ y ≠ cx.inp ∧ v1.head? = some 87 then v1.tail else r2.tail) := by
          split
          · rename_i q; exact tl s3 q.2.2 (by decide) (by decide)
          · exact s2
        obtain ⟨i1, i2, -⟩ := IH sv fP (by frag) e5
        dsimp only at h
        split at h
        · cases h
        rename_i q2
        obtain ⟨⟨w2, r4⟩, e6, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, -⟩ := IH (tl i2 (nn q2) (by decide) (by decide)) fO n e6
        injection h with h h'; subst h h'
        have own : FragG (if y.head? = some 14 ∧ y ≠ cx.inp ∧ v1.head? = some 87 then y else NIL) := by split; exact hy; exact fN
        exact ⟨by frag, j2, m2⟩
      · obtain ⟨⟨w1, r3⟩, e5, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, i3⟩ := IH s2 n n e5
        obtain ⟨⟨w2, r4⟩, e6, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, -⟩ := IH (tl i2 (i3 rfl (by decide)) (by decide) (by decide)) fO n e6
        injection h with h h'; subst h h'
        exact ⟨by frag, j2, m2⟩
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `if`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, i3⟩ := IH s1 n n e2
      obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨j1, j2, -⟩ := IH (tl i2 (i3 rfl (by decide)) (by decide) (by decide)) fO n e3
      dsimp only at h
      split at h
      · cases h
      rename_i q1
      obtain ⟨⟨w3, r4⟩, e4, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k1, k2, -⟩ := IH (tl j2 (nn q1) (by decide) (by decide)) fO n e4
      injection h with h h'; subst h h'
      exact ⟨by frag, k2, m2⟩
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `match`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH s1 n n e2
      obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨j1, j2, -⟩ := IH i2 n n e3
      injection h with h h'; subst h h'
      exact ⟨by frag, j2, m2⟩
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `e :: R`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH (.refl _) hq n e2
      dsimp only at h
      split at h
      · cases h
      rename_i q1
      obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨j1, j2, -⟩ := IH (tl i2 (nn q1) (by decide) (by decide)) hq hp e3
      injection h with h h'; subst h h'
      exact ⟨by frag, j2, m2⟩
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `[e, .., e]`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH s1 hq n e2
      dsimp only at h
      split at h
      · rename_i q1
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, -⟩ := IH (tl i2 q1 (by decide) (by decide)) hq hp e3
        injection h with h h'; subst h h'
        exact ⟨by frag, j2, m2⟩
      · cases h; exact ⟨by frag, i2, m2⟩
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · split at h
      · -- `( A ++ B ) ++ R`
        obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH s1 hq (by frag) e2
        dsimp only at h
        split at h
        · cases h
        rename_i q1
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        have q2 : r2.tail.head? = some 87 := Classical.not_not.1 (fun c => q1 (.inr c))
        obtain ⟨j1, j2, -⟩ := IH (tl (tl i2 (ne q1) (by decide) (by decide)) q2 (by decide) (by decide)) hq hp e3
        injection h with h h'; subst h h'
        exact ⟨by frag, j2, m2⟩
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨i1, i2, -⟩ := IH (.refl _) hq n e2
        dsimp only at h
        split at h
        · cases h
        rename_i q1
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨j1, j2, -⟩ := IH (tl i2 (nn q1) (by decide) (by decide)) hq hp e3
        injection h with h h'; subst h h'
        exact ⟨by frag, j2, m2⟩
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `( R )`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH s1 fO n e2
      dsimp only at h
      split at h
      · cases h
      · rename_i q1; cases h; exact ⟨by frag, tl i2 (nn q1) (by decide) (by decide), m2⟩
    · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2, -⟩ := IH (.refl _) hq n e2
      dsimp only at h
      split at h
      · cases h
      · cases h; exact ⟨by frag, i2, m2⟩

theorem upto_end {k : UInt64} : ∀ {f : Nat} {ts w r : W} {d : Nat}, upto k f ts d = some (w, r) → r ≠ [] → r.head? = some k ∨ r.head? = some 1
  | 0, _, _, _, _, h, _ => by simp [upto] at h
  | _ + 1, [], _, _, _, h, ne => by simp only [upto, Option.some.injEq, Prod.mk.injEq] at h; exact absurd h.2.symm ne
  | f + 1, x :: xs, w, r, d, h, ne => by
    simp only [upto] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · rename_i q; injection h with h; injection h with _ h; subst h
      rw [splitTok_app e]
      rcases q with q | q
      · rw [q]; exact .inr rfl
      · rw [q.1]; exact .inl rfl
    · obtain ⟨⟨w', r'⟩, h', h⟩ := Option.map_eq_some_iff.1 h
      injection h with _ h; subst h
      exact upto_end h' ne

theorem last_tok : ∀ (f : Nat) (c l : W), TokLG c → (last f c l = l ∨ (Suf c (last f c l) ∧ TokLG (last f c l)))
  | 0, _, _, _ => .inl rfl
  | f + 1, c, l, hc => by
    simp only [last]
    split
    · rename_i u r h
      have s1 := (upto_tok hc h).2
      have s2 := s1.trans (Suf.one (k := 17) rfl (by decide) (by decide))
      simp only [List.tail_cons] at s2
      rcases last_tok f r r (s2.tok hc).1 with i | ⟨i1, i2⟩
      · rw [i]; exact .inr ⟨s2, (s2.tok hc).1⟩
      · exact .inr ⟨s2.trans i1, i2⟩
    · exact .inl rfl

theorem bnd_tok {x T : W} (hx : FragG x) (hT : FragG T) : FragG (bnd x T) := by unfold bnd; frag

theorem arms_tok {cx : Cx} : ∀ (f : Nat) (b w : W), TokLG b → form.arms cx f b = some w → FragG w
  | 0, _, _, _, h => by simp [form.arms] at h
  | f + 1, b, w, hb, h => by
    simp only [form.arms] at h
    split at h
    · cases h
    obtain ⟨⟨p, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u1, u2⟩ := upto_tok hb e
    dsimp only at h
    split at h
    · cases h
    rename_i q1
    have s1 := u2.trans (Suf.one (Classical.not_not.1 (fun c => q1 (.inl c))) (by decide) (by decide))
    obtain ⟨⟨w1, r1⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i1, i2, -⟩ := tr_tok _ _ _ _ _ _ _ _ (s1.tok hb).1 fO fg_nil e1
    dsimp only at h
    split at h
    · cases h; frag
    · obtain ⟨w2, e2, h⟩ := Option.map_eq_some_iff.1 h
      have := arms_tok f _ _ ((s1.trans i2).tok hb).1 e2
      subst h; frag

theorem form_tok {ds : Defs} {n ts w : W} {b : Bool} (ht : TokLG ts) (h : form ds n ts = some (w, b)) : FragG w := by
  unfold form at h
  dsimp only at h
  obtain ⟨⟨hd, e⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨g, c⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, b'⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at e2 e3 h
  obtain ⟨h1, s1⟩ := upto_tok ht e1
  obtain ⟨h2, s2⟩ := upto_tok ht e2
  have a1 := up_app _ _ _ _ _ _ e1; have a2 := up_app _ _ _ _ _ _ e2
  have hc := (s2.tok ht).1
  obtain ⟨h3, s3⟩ : FragG t ∧ Suf c b' := by
    split at e3
    · rename_i q; injection e3 with e3; injection e3 with e3 e4; rw [q, ← e3, ← e4]; exact ⟨fg_nil, .refl _⟩
    · exact upto_tok hc e3
  generalize inp (ts.length + 1) (if e = [] then g else hd) = xi at h
  have all : ∀ (cx : Cx) (F : Nat), (tr cx F 2 0 [] [] ts).map (fun (w, _) => (w, false)) = some (w, b) → FragG w := by
    intro cx F h
    obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    injection h with h h'; subst h
    exact (tr_tok F 2 0 [] [] ts w1 r1 ht fg_nil fg_nil e).1
  -- the body, if it stands behind a `:=`
  have hE : e ≠ [] → e.head? = some 9 ∨ e.head? = some 1 := fun ne => upto_end e1 ne
  have body : ∀ {cx : Cx} {F : Nat} {w1 r1 : W}, e ≠ [] → tr cx F 0 0 O [] e.tail = some (w1, r1) → FragG w1 := by
    intro cx F w1 r1 ne h
    have s : Suf ts e.tail := s1.trans (by rcases hE ne with q | q <;> exact Suf.one q (by decide) (by decide))
    exact (tr_tok _ _ _ _ _ _ _ _ (s.tok ht).1 fO fg_nil h).1
  split at h
  · exact all _ _ h
  split at h
  · split at h
    · cases h
    rename_i ne
    obtain ⟨⟨w1, r1⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
    have := body ne e4
    dsimp only at h
    split at h
    · injection h with h; injection h with h h'; subst h; frag
    · cases h
  split at h
  · rename_i q1
    split at h
    · exact all _ _ h
    obtain ⟨⟨w1, r1⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
    have := body q1.1 e4
    have dr : FragG (hd.drop g.length) := by
      have x : hd.drop g.length = LstSpec.sl c e.length := by
        have l1 := congrArg List.length a1; rw [List.length_append] at l1
        have l2 := congrArg List.length a2; rw [List.length_append] at l2
        have : hd = ts.take (ts.length - e.length) := by rw [show ts.length - e.length = hd.length by omega]; conv => rhs; rw [a1]
                                                         simp
        rw [this, List.drop_take]; unfold LstSpec.sl
        have y : ts.drop g.length = c := by conv => lhs; rw [a2]
                                            simp
        rw [y]; congr 1; omega
      rw [x]; exact sl_fg ht s2 s1
    dsimp only at h
    split at h
    · injection h with h; injection h with h h'; subst h
      have := bnd_tok fO (T := [4]) (fg_kws _ (by decide))
      frag
    · cases h
  · split at h
    · exact all _ _ h
    obtain ⟨w1, e4, h⟩ := Option.map_eq_some_iff.1 h
    have i1 := arms_tok _ _ _ (s3.tok hc).1 e4
    have tt := frag_tok h3
    injection h with h h'; subst h
    rcases last_tok (t.length + 1) t [] tt with q | ⟨q1, q2⟩
    · rw [q]; simp only [List.length_nil, Nat.sub_zero, List.take_length, List.append_nil]; frag
    · have x := sl_fg tt (.refl t) q1
      unfold LstSpec.sl at x
      have y := tokG_frag q2
      frag

theorem go_tok : ∀ (f : Nat) (ds : Defs) (ts w : W), TokLG ts → go f ds ts = some w → FragG w
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ds, ts, w, ht, h => by
    simp only [go] at h
    split at h
    · cases h; exact fg_nil
    split at h
    · rename_i q1
      have s0 := Suf.one q1 (by decide) (by decide)
      obtain ⟨⟨n, r⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hr, hn⟩ := splitQ (s0.tok ht).1 e1
      have hn : FragG n := hn
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨d, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u1, u2⟩ := upto_tok hr e2
      obtain ⟨⟨w1, b⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w2, e4, h⟩ := Option.map_eq_some_iff.1 h
      have i1 := form_tok (frag_tok u1) e3
      have i2 := go_tok f _ _ _ (u2.tok hr).1 e4
      dsimp only at h
      subst h; frag
    · obtain ⟨⟨d, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u1, u2⟩ := upto_tok ht e2
      obtain ⟨w2, e4, h⟩ := Option.map_eq_some_iff.1 h
      have i2 := go_tok f _ _ _ (u2.tok ht).1 e4
      dsimp only at h
      subst h; frag

theorem tokQ_frag {b o c : Bool} {l : W} (h : TokLQ b o c l) : ∀ r, TokLQ b o c r → TokLQ b o c (l ++ r) := by
  induction h with
  | nil => exact fun _ h => h
  | kw t h5 h14 hk _ ih => exact fun r hr => .kw t h5 h14 hk (ih r hr)
  | num bs h8 hb _ ih => exact fun r hr => by rw [List.append_assoc]; exact .num bs h8 hb (ih r hr)
  | id nm hn hb _ ih => exact fun r hr => by simpa using TokLQ.id nm hn hb (ih r hr)
  | pp t hk _ ih => exact fun r hr => .pp t hk (ih r hr)
  | op t ho hk _ ih => exact fun r hr => .op t ho hk (ih r hr)
  | cm t l u _ ih => exact fun r hr => .cm t l u (ih r hr)
  | fn t hb l u _ ih => exact fun r hr => .fn t hb l u (ih r hr)
  | cn t hc hk _ ih => exact fun r hr => .cn t hc hk (ih r hr)

theorem suf_tokQ {b o c : Bool} {ts a : W} (h : Suf ts a) (ht : TokLQ b o c ts) : TokLQ b o c a ∧ ∃ w, ts = w ++ a ∧ ∀ r, TokLQ b o c r → TokLQ b o c (w ++ r) := by
  induction h with
  | refl => exact ⟨ht, [], rfl, fun _ h => h⟩
  | @step _ a' _ _ e _ ih =>
    obtain ⟨h1, h2⟩ := splitQ ht e
    obtain ⟨g1, w, g2, g3⟩ := ih h1
    exact ⟨g1, a' ++ w, by rw [splitTok_app e]; simp [g2], fun r hr => by rw [List.append_assoc]; exact h2 _ (g3 r hr)⟩

theorem cat_tok {k T : W} (hk : FragG k) (hT : FragG T) : FragG (cat k T) := by
  have n : FragG (nm 110) := fg_nm 110 (by decide); have x : FragG (nm 120) := fg_nm 120 (by decide); have i : FragG (nm 105) := fg_nm 105 (by decide)
  have b1 := bnd_tok n (T := [35]) (fg_kws _ (by decide)); have b2 := bnd_tok x hT; have b3 := bnd_tok i (T := [3]) (fg_kws _ (by decide)); have b4 := bnd_tok fO (T := [4]) (fg_kws _ (by decide))
  unfold cat; dsimp only; frag
theorem app_tok {a k T : W} (ha : FragG a) (hk : FragG k) (hT : FragG T) : FragG (app a k T) := by
  have x : FragG (nm 120) := fg_nm 120 (by decide)
  have b2 := bnd_tok x hT; have b4 := bnd_tok fO (T := [4]) (fg_kws _ (by decide))
  unfold app; dsimp only; frag

/-- `pre`, given which names occur -/
def preB (a b c d : Bool) : W :=
  (if a then cat CAT [4] ++ app APP CAT [4] else []) ++ (if b ∨ c then cat CAI [37, 38] else []) ++ (if b then app API CAI [37, 38] else []) ++ (if d then [1] ++ NIL ++ [8, 37, 38, 9, 30, 31] else [])
set_option maxRecDepth 100000 in
theorem preB_no : ∀ a b c d : Bool, has 0 ((preB a b c d).length + 1) (preB a b c d) = false := by decide +kernel

/-- the helper defs are whole tokens, without `::` and `++` -/
theorem pre_tok (o : W) : TokLF (pre o) := by
  have t4 : FragG [4] := fg_kws _ (by decide)
  have tL : FragG [37, 38] := fg_kws _ (by decide)
  have g1 := cat_tok fT t4; have g2 := cat_tok fK tL; have g3 := app_tok fA fT t4; have g4 := app_tok fI fK tL
  have H : FragG (pre o) := by
    unfold pre; dsimp only
    refine fg_app (fg_app (fg_app ?_ ?_) ?_) ?_
    · split; exact fg_app g1 g3; exact fg_nil
    · split; exact g2; exact fg_nil
    · split; exact g4; exact fg_nil
    · split
      · frag
      · exact fg_nil
  exact noCons_tok ((pre o).length + 1) _ (by omega) (frag_tok H) (preB_no (occ APP (o.length + 1) o) (occ API (o.length + 1) o) (occ CAI (o.length + 1) o) (occ NIL (o.length + 1) o))

/-- **the building stage gives whole tokens**, without `::` and `++` -/
theorem bld_tokWF {ts o : W} (ht : TokLG ts) (h : bld ts = some o) : TokLF o := by
  unfold bld at h
  split at h
  · rename_i q; cases h; exact noCons_tok _ _ (by omega) ht q.1
  obtain ⟨u, e, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i q
    obtain ⟨⟨a, r⟩, e1, h⟩ := Option.map_eq_some_iff.1 h
    have g := noCons_tok _ _ (Nat.lt_succ_self _) (frag_tok (go_tok _ _ _ _ ht e)) q.2
    have s := upto_suf _ _ _ _ _ _ e1
    obtain ⟨hr, w, e2, hw⟩ := suf_tokQ s g
    rw [up_app _ _ _ _ _ _ e1] at e2
    have := List.append_cancel_right e2
    subst this
    dsimp only at h
    subst h
    rw [List.append_assoc]; exact hw _ (tokQ_frag (pre_tok u) r hr)
  · cases h

end BldSpec

