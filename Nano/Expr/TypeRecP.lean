/- Nano/Expr/TypeRecP: what is proved about the type records (`TypeRec.typeRecs`). -/
import Nano.Expr.TypeRec
import Nano.Lexer.TypSize
import Nano.Expr.ChkEmit
import Nano.Expr.ShapeP
namespace TypeRec
open DsSpec TypSpec TypSound ParSpec
variable {ss : List S} {ds : List D}

/-- from `ts` on, `r` is reached token by token, without a `structure` or `inductive` -/
inductive Eat : W → W → Prop
  | nil {ts} : Eat ts ts
  | tok {ts a r r' : W} (h : splitTok ts = some (a, r)) (n : a ≠ [STR] ∧ a ≠ [IND]) (H : Eat r r') : Eat ts r'
theorem Eat.trans {a b c : W} (h : Eat a b) (g : Eat b c) : Eat a c := by
  induction h with
  | nil => exact g
  | tok h n _ ih => exact .tok h n (ih g)
theorem Eat.kw (k : UInt64) (h : (k != 5 && k != 14 && k != STR && k != IND) = true) {r r' : W} (H : Eat r r') : Eat (k :: r) r' := by
  simp at h; exact .tok (a := [k]) (by simp [splitTok, h.1.1.1, h.1.1.2]) (by simp [h.1.2, h.2]) H
theorem Eat.name {ts n r r' : W} (h : TypSpec.name ts = some (n, r)) (H : Eat r r') : Eat ts r' := by
  simp only [TypSpec.name, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, b, h1, h2⟩ := h
  split at h2
  · cases h2; rename_i e; exact .tok h1 (by constructor <;> (rintro rfl; simp [STR, IND] at e)) H
  · cases h2
theorem Eat.len {a b : W} (h : Eat a b) : b.length ≤ a.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | tok h _ _ ih => have := splitTok_app h; have l := splitTok_len h; subst this; rw [List.length_append]; omega

theorem Eat.suf {a b : W} (h : Eat a b) : ∃ x, a = x ++ b := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | tok h _ _ ih => obtain ⟨x, rfl⟩ := ih; exact ⟨_ ++ x, by rw [splitTok_app h, List.append_assoc]⟩

theorem fldEq_eat {c : Nat} {ts r : W} {i : Nat} {f : Fld} (h : fldEq ss c ts = some (i, f, r)) : Eat ts r := by
  simp only [fldEq, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨x, r1, h1, h⟩ := h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨_, _, _, _, _, rfl⟩ := h
    exact .name h1 (.kw 9 (by decide) .nil)
  · cases h
theorem fin_eat {s : St} {t d : Nat} {b : Bool} {w0 r0 w r : W} {s' : St} (h : ((done s t).map fun (w', s2) => (opn d b ++ w0 ++ shut b ++ w', s2, r0)) = some (w, s', r)) : r = r0 := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, _, _, _, _, h⟩ := h; exact h.symm
theorem fin2_eat {s : St} {t : Nat} {w0 r0 w r : W} {s' : St} (h : ((done s t).map fun (w', s2) => (w0 ++ w', s2, r0)) = some (w, s', r)) : r = r0 := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, _, _, _, _, h⟩ := h; exact h.symm
theorem arity_kw {k : UInt64} {n : Nat} (h : arity k = some n) : k ≠ STR ∧ k ≠ IND := by constructor <;> (rintro rfl; simp [arity, STR, IND] at h)

theorem arm_eat {env : List (W × Nat)} {c : Nat} : ∀ (f : Nat) {seen l : List Nat} {ts r : W}, arm ss env c f seen ts = some (l, r) → Eat ts r
  | 0, _, _, _, _, h => by cases h
  | f + 1, seen, l, ts, r, h => by
    simp only [arm, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, c', i, -, h⟩ := h
    split at h
    · cases h
    split at h
    · cases h; exact .name h1 (.kw 33 (by decide) .nil)
    · exact .name h1 (.kw 18 (by decide) (arm_eat f h))
    · cases h
theorem opnd_eat {s : St} {ts w r : W} {s' : St} (H : opnd ss ds s ts = some (w, s', r)) : Eat ts r := by
  unfold opnd at H
  obtain ⟨⟨a, r0⟩, h0, H⟩ := Option.bind_eq_some_iff.1 H
  simp only at H
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by rw [ha]; decide) ?_
    split at H
    · cases H
    · split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r2, h1, H⟩ := H
        split at H
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨y, r3, h3, H⟩ := H
          split at H
          · split at H
            · cases H
            · cases H; exact .kw 6 (by decide) (.name h1 (.kw 15 (by decide) (.name h3 (.kw 7 (by decide) (.kw 9 (by decide) .nil)))))
          · cases H
        · cases H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, h1, H⟩ := H
        split at H
        · cases H
        split at H
        · cases H; exact .name h1 (.kw 9 (by decide) .nil)
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨y, r3, h3, c, -, H⟩ := H
          split at H
          · split at H <;> (cases H; exact .name h1 (.kw 8 (by decide) (.name h3 (.kw 9 (by decide) .nil))))
          · cases H
        · cases H
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by rw [ha]; decide) ?_
    split at H
    · cases H
    · split at H
      · split at H
        · cases H
        · simp only [Option.map_eq_some_iff, Prod.exists] at H
          obtain ⟨l, r1, h1, H⟩ := H
          split at H <;> (cases H; exact arm_eat _ h1)
      · cases H
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by rw [ha]; decide) ?_
    split at H <;> cases H; exact .nil
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by rw [ha]; decide) ?_
    split at H
    · cases H
    · cases H; exact .nil
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by rw [ha]; decide) ?_
    split at H
    · split at H
      · rename_i e; subst e
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at H
        obtain ⟨_, -, _, -, H⟩ := H; cases H; exact .kw _ (by decide) .nil
      split at H
      · rename_i e; subst e
        simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, hf, H⟩ := H
        split at H
        · cases H
        · cases H; exact .kw _ (by decide) (fldEq_eat hf)
      split at H
      · rename_i e; subst e
        simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨p, r2, hn, c, _, -, H⟩ := H
        split at H
        · cases H
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at H
          obtain ⟨t', hr, k, f, r3, hf, H⟩ := H; cases H
          exact .kw _ (by decide) (.name hn (fldEq_eat hf))
      · cases H; exact .nil
    · cases H
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · rw [fin_eat H]; exact .tok h0 (by constructor <;> (rintro rfl; simp [STR, IND] at ha)) .nil
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by rw [ha]; decide) ?_
    split at H
    · rw [fin_eat H]; exact .kw 31 (by decide) .nil
    · cases H
  replace H := ite_some H; rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · refine .tok h0 (by constructor <;> (rintro rfl; simp [STR, IND] at ha)) ?_
    split at H
    · rw [fin_eat H]; exact .nil
    split at H
    · rw [fin2_eat H]; exact .nil
    · split at H
      · split at H
        · cases H
        · simp only [Option.bind_eq_some_iff] at H
          obtain ⟨d, -, H⟩ := H
          split at H
          · rw [fin_eat H]; exact .nil
          · split at H <;> cases H; exact .nil
      · split at H
        · cases H
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at H
          obtain ⟨_, -, H⟩ := H
          split at H
          · cases H
          · obtain ⟨_, -, H⟩ := Option.map_eq_some_iff.1 H; cases H; exact .nil
      · cases H
  · split at H
    · simp only [Option.bind_eq_some_iff] at H
      obtain ⟨n, hn, H⟩ := H
      refine .tok h0 (by simpa using arity_kw hn) ?_
      split at H
      · rw [fin_eat H]; exact .nil
      · split at H <;> cases H; exact .nil
    · cases H

theorem isOp_kw {k : UInt64} (h : isOp k = true) : (k != 5 && k != 14 && k != STR && k != IND) = true := by
  simp only [Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; revert h; decide)
theorem oper_eat {s : St} {k : UInt64} {r0 w r : W} {s' : St} (H : oper ss s k r0 = some (w, s', r)) : Eat (k :: r0) r := by
  unfold oper at H
  split at H
  · rename_i hk
    split at H <;> cases H; exact .kw _ (isOp_kw hk) .nil
  simp only [Option.bind_eq_some_iff] at H
  obtain ⟨s1, -, H⟩ := H
  split at H
  · cases H
  split at H
  · split at H <;> cases H; rename_i e; rw [e.1]; exact .kw _ (by decide) .nil
  · split at H
    · cases H
    rename_i e; simp only [not_or, ne_eq, Decidable.not_not] at e; rw [e.1]
    split at H
    · rename_i e2; cases H
      cases r0 with
      | nil => cases e2
      | cons x r0 => simp only [List.head?_cons, Option.some.injEq] at e2; subst e2; exact .kw _ (by decide) (.kw _ (by decide) .nil)
    · simp only [Option.map_eq_some_iff, Prod.exists] at H
      obtain ⟨l, r1, h1, H⟩ := H
      split at H <;> (cases H; exact .kw _ (by decide) (arm_eat _ h1))
  · split at H <;> cases H; rename_i e; subst e; exact .kw _ (by decide) .nil
  · split at H
    · rename_i e; subst e; split at H <;> cases H; exact .kw _ (by decide) .nil
    split at H
    · rename_i e; split at H <;> cases H; rcases e with rfl | rfl | rfl <;> exact .kw _ (by decide) .nil
    · split at H <;> cases H; rename_i e; subst e; exact .kw _ (by decide) .nil
  · split at H <;> cases H; rename_i e; subst e; exact .kw _ (by decide) .nil
  · split at H
    · rename_i e; subst e; rw [fin2_eat H]; exact .kw _ (by decide) .nil
    · split at H <;> cases H; rename_i e; rw [e.1]; exact .kw _ (by decide) .nil
  · simp only [Option.bind_eq_some_iff] at H
    obtain ⟨_, -, H⟩ := H
    split at H
    · split at H <;> cases H; rename_i e; subst e; exact .kw _ (by decide) .nil
    · split at H
      · split at H
        · rename_i e; subst e; rw [fin2_eat H]; exact .kw _ (by decide) (.kw 7 (by decide) .nil)
        · cases H
      · cases H
  · simp only [Option.bind_eq_some_iff] at H
    obtain ⟨_, -, H⟩ := H
    split at H
    · split at H
      · rename_i e; subst e
        simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, hf, H⟩ := H
        split at H <;> cases H; exact .kw _ (by decide) (fldEq_eat hf)
      · cases H
    · split at H
      · split at H
        · rename_i e; subst e; rw [fin2_eat H]; exact .kw _ (by decide) (.kw 7 (by decide) .nil)
        · cases H
      · cases H
  · simp only [Option.bind_eq_some_iff] at H
    obtain ⟨_, -, H⟩ := H
    split at H
    · rename_i e; subst e
      simp only [Option.bind_eq_some_iff, Prod.exists] at H
      obtain ⟨_, _, _, hf, H⟩ := H
      split at H <;> cases H; exact .kw _ (by decide) (fldEq_eat hf)
    · split at H
      · rename_i e; subst e
        split at H
        · rw [fin2_eat H]; exact .kw _ (by decide) (.kw 7 (by decide) .nil)
        · cases H
      · cases H
  · cases H

theorem expr_eat : ∀ (f : Nat) {s : St} {ts w r : W}, expr ss ds f s ts = some (w, r) → Eat ts r
  | 0, _, _, _, _, h => by cases h
  | f + 1, s, ts, w, r, h => by
    simp only [expr] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨_, _, _, h1, _, _, h2, rfl, rfl⟩ := h
      exact (opnd_eat h1).trans (expr_eat f h2)
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨_, -, h⟩ := h
        split at h <;> cases h; exact .nil
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨_, _, _, h1, _, _, h2, rfl, rfl⟩ := h
          exact (oper_eat h1).trans (expr_eat f h2)
        · cases h
theorem body_eat {bs : List (W × Nat)} {res : Nat} {ts w r : W} (h : body ss ds bs res ts = some (w, r)) : Eat ts r ∧ ∀ b ∈ bs, okVar ss b.1 = true := by
  unfold body at h
  split at h
  · rename_i ok
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨_, _, h1, rfl, rfl⟩ := h; exact ⟨expr_eat _ h1, fun b hb => List.all_eq_true.1 ok b hb⟩
  · cases h
theorem pre_eat : ∀ (f : Nat) {ts w r : W} {ns : List W}, pre f ts = (ns, w, r) → Eat ts r
  | 0, ts, w, r, ns, h => by simp only [pre] at h; cases h; exact .nil
  | f + 1, ts, w, r, ns, h => by
    simp only [pre] at h
    split at h
    · rename_i n r1 hn
      cases hp : pre f r1 with
      | mk ns1 q => obtain ⟨w1, r2⟩ := q; rw [hp] at h; cases h; exact .name hn (.kw 15 (by decide) (pre_eat f hp))
    · cases h; exact .nil
theorem pats_eat : ∀ (f : Nat) {ts w r : W} {ns : List W}, pats f ts = some (ns, w, r) → Eat ts r
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, ns, h => by
    unfold pats at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨n, r1, h1, l, w', r2, h2, rfl, rfl, rfl⟩ := h
      exact .kw 15 (by decide) (.name h1 (pats_eat f h2))
    · cases h; exact .kw 19 (by decide) .nil
    · cases h
/-- a clause starts at its `|`, before and after -/
theorem clause_eat {step : Bool} {cs : List Nat} {res : Nat} {ts w r : W} (h : clause ss ds step cs res ts = some (w, r)) :
    Eat ts r ∧ ts.head? = some 18 ∧ w.head? = some 18 ∧ r.length < ts.length := by
  unfold clause at h
  split at h
  · rename_i r0
    cases hp : pre (r0.length + 1) r0 with
    | mk n0 q =>
    obtain ⟨w0, rr⟩ := q
    rw [hp] at h
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, w1, nb, r2, h2, ns, w', r3, h3, h⟩ := h
    have e1 := pre_eat _ hp
    have e2 : Eat rr r2 := by
      split at h2
      · split at h2 <;> cases h2
        rename_i e
        have t1 : r1 = [10, 5, 1, 0, 0, 0, 0, 0, 0, 0] ++ r1.drop 10 := by rw [← e.2, List.take_append_drop]
        refine .tok h1 (by constructor <;> (rintro rfl; simp [STR, IND] at e)) ?_
        generalize r1.drop 10 = q at t1; subst t1
        exact .kw 10 (by decide) (.tok (a := [5, 1, 0, 0, 0, 0, 0, 0, 0]) (r := q) (by simp [splitTok]) (by decide) .nil)
      · split at h2 <;> cases h2
        rename_i e; exact .tok h1 (by rw [e]; decide) .nil
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨_, _, h4, rfl, rfl⟩ := h
      have E := ((e1.trans e2).trans (pats_eat _ h3)).trans (body_eat h4).1
      exact ⟨.kw 18 (by decide) E, rfl, rfl, by have := E.len; simp; omega⟩
  · cases h

/-! ## headers -/
/-- the records and the table of the types stage -/
structure Rel (rs : List Rec) (ss : List S) : Prop where
  name : rs.map (fun r => wd r.name) = ss.map (·.name)
  words : rs.map (·.words) = ss.map (·.type)
variable {rs : List Rec}
theorem Rel.len (R : Rel rs ss) : rs.length = ss.length := by have := congrArg List.length R.name; simpa using this
theorem Rel.at (R : Rel rs ss) {k : Nat} {s : S} (h : ss[k]? = some s) : ∃ r, rs[k]? = some r ∧ wd r.name = s.name ∧ r.words = s.type := by
  have a := congrArg (·[k]?) R.name; have b := congrArg (·[k]?) R.words
  simp only [List.getElem?_map, h, Option.map_some] at a b
  cases e : rs[k]? with
  | none => rw [e] at a; cases a
  | some r => rw [e] at a b; simp at a b; exact ⟨r, rfl, a, b⟩
theorem Rel.some (R : Rel rs ss) {n : W} {c : Nat} (h : codeOf ss n = some c) : 4 ≤ c ∧ ∃ r, rs[c - 4]? = Option.some r ∧ wd r.name = n ∧ r.words = tyW ss c := by
  obtain ⟨h2, s, hr, hs⟩ := codeOf_row h
  obtain ⟨r, e1, e2, e3⟩ := R.at hs
  refine ⟨h2, r, e1, ?_, by simp [tyW, hr, e3]⟩
  simp only [codeOf, Option.map_eq_some_iff] at h
  obtain ⟨k, h, rfl⟩ := h
  obtain ⟨h1, h3, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [Nat.add_sub_cancel, List.getElem?_eq_getElem h1] at hs; injection hs with hs; subst hs
  rw [e2]; exact beq_iff_eq.1 h3
theorem Rel.none (R : Rel rs ss) {n : W} (h : codeOf ss n = none) : ∀ r ∈ rs, wd r.name ≠ n := by
  intro r hr e
  have : wd r.name ∈ ss.map (·.name) := R.name ▸ List.mem_map.2 ⟨r, hr, rfl⟩
  obtain ⟨s, hs, e2⟩ := List.mem_map.1 this
  simp only [codeOf, Option.map_eq_none_iff] at h
  have := List.findIdx?_eq_none_iff.1 h s hs; simp [e2, e] at this

theorem ident_self : ∀ (l : W) {m r : W}, identTok l = some (m, r) → identTok m = some (m, []) ∧ (chars m).flatMap (fun c => [1, c]) ++ [0] = m := by
  intro l
  induction l using identTok.induct with
  | case1 r => intro m r' h; simp only [identTok] at h; cases h; exact ⟨rfl, rfl⟩
  | case2 b r ih =>
    intro m r' h; simp only [identTok, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨m', _, h, rfl, rfl⟩ := h
    obtain ⟨a, c⟩ := ih h
    exact ⟨by simp [identTok, a], by simp [chars, c]⟩
  | case3 l h1 h2 => intro m r h; unfold identTok at h; split at h <;> first | (exfalso; first | exact h1 _ rfl | exact h2 _ _ rfl) | cases h
/-- a name's token -/
theorem name_self {ts n r : W} (h : TypSpec.name ts = some (n, r)) : ts = n ++ r ∧ splitTok n = some (n, []) ∧ wd (chars n.tail) = n := by
  simp only [TypSpec.name, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, b, h1, h2⟩ := h
  split at h2 <;> cases h2
  rename_i e
  refine ⟨splitTok_app h1, ?_⟩
  unfold splitTok at h1
  split at h1
  · cases h1
  · split at h1
    · split at h1 <;> cases h1; simp at e
    · split at h1
      · simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h1
        obtain ⟨m, _, h3, rfl, rfl⟩ := h1
        obtain ⟨p, q⟩ := ident_self _ h3
        exact ⟨by simp [splitTok, p], by simp only [wd, List.tail_cons, List.cons_append, q]⟩
      · cases h1; simp at e; simp_all
theorem Header.app {a a' b b' : W} (h : Header rs a a') (g : Header rs b b') : Header rs (a ++ b) (a' ++ b') := by
  induction h with
  | nil => exact g
  | same t n _ ih => rw [List.append_assoc, List.append_assoc]; exact .same t n ih
  | type m _ ih => rw [List.append_assoc, List.append_assoc]; exact .type m ih
theorem Header.kw (k : UInt64) (h : (k != 5 && k != 14) = true) : Header rs [k] [k] := by
  simp at h
  exact .same (a := [k]) (h := []) (h' := []) (by simp [splitTok, h.1, h.2]) (fun r _ e => by have := congrArg List.length e; simp [wd] at this) .nil

theorem plain_hdr : ∀ (ts : W) (d : Nat) {w r : W}, plainTy d ts = (w, r) → ts = w ++ r ∧ Header rs w w ∧ Eat ts r
  | [], d, w, r, h => by simp only [plainTy] at h; cases h; exact ⟨rfl, .nil, .nil⟩
  | k :: t, d, w, r, h => by
    simp only [plainTy] at h
    split at h
    · cases h; exact ⟨rfl, .nil, .nil⟩
    · split at h
      · rename_i hk
        have hk' : (k != 5 && k != 14 && k != STR && k != IND) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; revert hk; decide)
        cases hp : plainTy (if k = 6 then d + 1 else if k = 7 then d - 1 else d) t with
        | mk w1 r1 =>
        obtain ⟨g1, g2, g3⟩ := plain_hdr t _ hp
        rw [hp] at h; cases h
        exact ⟨by rw [g1]; rfl, (Header.kw k (by simp only [Bool.and_eq_true] at hk' ⊢; exact hk'.1.1)).app g2, .kw k hk' g3⟩
      · cases h; exact ⟨rfl, .nil, .nil⟩
theorem ty_hdr (R : Rel rs ss) {ts w r : W} {c : Nat} (h : ty ss ts = some (c, w, r)) : ∃ a, ts = a ++ r ∧ Header rs a w ∧ Eat ts r := by
  unfold ty at h
  split at h
  · rename_i n r' hn
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨c', hc, rfl, rfl, rfl⟩ := h
    obtain ⟨-, q, q1, q2, q3⟩ := R.some hc
    have := Header.type (rs := rs) (List.mem_of_getElem? q1) .nil
    rw [q2, q3, List.append_nil, List.append_nil] at this
    exact ⟨n, (name_self hn).1, this, .name hn .nil⟩
  · cases hp : plainTy 0 ts with
    | mk w1 r1 =>
    rw [hp] at h; simp only at h
    split at h <;> cases h
    exact ⟨_, plain_hdr ts 0 hp⟩
theorem names_hdr : ∀ (f : Nat) {ts r : W} {ns : List W}, names f ts = (ns, r) → ts = ns.flatten ++ r ∧ (∀ n ∈ ns, splitTok n = some (n, [])) ∧ Eat ts r
  | 0, ts, r, ns, h => by simp only [names] at h; cases h; exact ⟨rfl, by simp, .nil⟩
  | f + 1, ts, r, ns, h => by
    simp only [names] at h
    split at h
    · rename_i n r1 hn
      cases hp : names f r1 with
      | mk ns1 r2 =>
      rw [hp] at h; cases h
      obtain ⟨g1, g2, g3⟩ := names_hdr f hp
      obtain ⟨a1, a2, -⟩ := name_self hn
      exact ⟨by rw [a1, g1]; simp, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact a2; exact g2 x hx, .name hn g3⟩
    · cases h; exact ⟨rfl, by simp, .nil⟩
theorem flat_hdr : ∀ (ns : List W), (∀ n ∈ ns, splitTok n = some (n, [])) → (∀ n ∈ ns, ∀ r ∈ rs, wd r.name ≠ n) → Header rs ns.flatten ns.flatten
  | [], _, _ => .nil
  | n :: ns, h, g => by
    rw [List.flatten_cons]; exact .same (h n (by simp)) (g n (by simp)) (flat_hdr ns (fun x hx => h x (by simp [hx])) fun x hx => g x (by simp [hx]))
theorem okVar_none {n : W} (h : okVar ss n = true) : codeOf ss n = none := by simp only [okVar, Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1
theorem binders_hdr (R : Rel rs ss) : ∀ (f : Nat) {ts w r : W} {bs : List (W × Nat)}, binders ss f ts = some (bs, w, r) → (∀ b ∈ bs, okVar ss b.1 = true) →
    ∃ a, ts = a ++ r ∧ Header rs a w ∧ Eat ts r
  | 0, _, _, _, _, h, _ => by cases h
  | f + 1, ts, w, r, bs, h, ok => by
    unfold binders at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      simp only at h
      cases hp : names (f + 1) ts' with
      | mk ns r0 =>
      obtain ⟨n1, n2, n3⟩ := names_hdr _ hp
      rw [hp] at h; simp only at h
      split at h
      · rename_i r1
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨c, w1, r2, h1, h⟩ := h
        obtain ⟨a1, t1, t2, t3⟩ := ty_hdr R h1
        split at h
        · rename_i r3
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨bs', w', r4, h2, rfl, rfl, rfl⟩ := h
          obtain ⟨a2, g1, g2, g3⟩ := binders_hdr R f h2 fun b hb => ok b (by simp [hb])
          refine ⟨[6] ++ ns.flatten ++ [8] ++ a1 ++ [7] ++ a2, by rw [n1, t1, g1]; simp, ?_, .kw 6 (by decide) (n3.trans (.kw 8 (by decide) (t3.trans (.kw 7 (by decide) g3))))⟩
          exact ((((((Header.kw 6 (by decide)).app (flat_hdr ns n2 fun n hn => R.none (okVar_none (ok (n, c) (by simp [hn]))))).app (.kw 8 (by decide))).app t2).app (.kw 7 (by decide)))).app g2
        · cases h
      · cases h
    · cases h; exact ⟨[], rfl, .nil, .nil⟩
theorem arrows_hdr (R : Rel rs ss) : ∀ (f : Nat) {ts w r : W} {cs : List Nat}, arrows ss f ts = some (cs, w, r) → ∃ a, ts = a ++ r ∧ Header rs a w ∧ Eat ts r
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, cs, h => by
    simp only [arrows, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨c, w1, r1, h1, h⟩ := h
    obtain ⟨a1, t1, t2, t3⟩ := ty_hdr R h1
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨cs', w', r3, h2, rfl, rfl, rfl⟩ := h
      obtain ⟨a2, g1, g2, g3⟩ := arrows_hdr R f h2
      exact ⟨a1 ++ [17] ++ a2, by rw [t1, g1]; simp, (t2.app (.kw 17 (by decide))).app g2, t3.trans (.kw 17 (by decide) g3)⟩
    · cases h; exact ⟨a1, t1, t2, t3⟩

/-! ## declarations -/
theorem decls_src (R : Rel rs ss) : ∀ (f : Nat) {ts r : W} {fs : List (W × Nat)}, decls ss f ts = some (fs, r) →
    ts = (fs.map fun f => (chars f.1.tail, fieldTy rs f.2)).flatMap fieldW ++ r ∧ Eat ts r
  | 0, _, _, _, h => by cases h
  | f + 1, ts, r, fs, h => by
    simp only [decls] at h
    split at h
    · rename_i x r0 hx
      obtain ⟨x1, -, x3⟩ := name_self hx
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨c, r1, h1, l, r2, h2, h⟩ := h
      split at h <;> cases h
      obtain ⟨g1, g2⟩ := decls_src R f h2
      have T : r0 = (fieldTy rs c).words ++ r1 ∧ Eat r0 r1 := by
        unfold fldTy at h1; split at h1
        · cases h1; exact ⟨rfl, .kw 3 (by decide) .nil⟩
        · cases h1; exact ⟨rfl, .kw 36 (by decide) .nil⟩
        · cases h1; exact ⟨rfl, .kw 37 (by decide) (.kw 38 (by decide) .nil)⟩
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h1
          obtain ⟨T, r3, hT, c', hc, rfl, rfl⟩ := h1
          obtain ⟨c2, q, q1, q2, -⟩ := R.some hc
          exact ⟨by simp only [fieldTy, q1, show ¬ c' = 2 by omega, show ¬ c' = 3 by omega, show ¬ c' < 4 by omega, ite_false, FieldTy.words, q2]; exact (name_self hT).1, .name hT .nil⟩
      refine ⟨?_, .name hx (.kw 8 (by decide) (T.2.trans g2))⟩
      rw [List.map_cons, List.flatMap_cons, fieldW, x3, x1, T.1, List.append_assoc _ _ r, ← g1]; simp
    · cases h; exact ⟨rfl, .nil⟩

theorem recs_eat {ts r : W} (E : Eat ts r) {x : List Rec} (h : ∀ g, r.length < g → recs g rs ss r = some x) : ∀ g, ts.length < g → recs g rs ss ts = some x := by
  induction E with
  | nil => exact h
  | @tok ts a r _ e n _ ih =>
    intro g hg
    have := splitTok_app e; have l := splitTok_len e
    have hl : ts.length = a.length + r.length := by rw [this, List.length_append]
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    cases ts with
    | nil => cases e
    | cons k t => simp only [recs, e, Option.bind_some, n.1, n.2, ite_false]; exact ih h g (by omega)
theorem declared_eat {ts r : W} (E : Eat ts r) {x : List W} (h : ∀ g, r.length < g → declared g r = x) : ∀ g, ts.length < g → declared g ts = x := by
  induction E with
  | nil => exact h
  | @tok ts a r _ e n _ ih =>
    intro g hg
    have := splitTok_app e; have l := splitTok_len e
    have hl : ts.length = a.length + r.length := by rw [this, List.length_append]
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [declared, e, n.1, n.2, or_self, ite_false]; exact ih h g (by omega)

theorem names_src : ∀ (f : Nat) {ts r : W} {ns : List W}, names f ts = (ns, r) → (ns.map fun n => chars n.tail).flatMap wd = ns.flatten
  | 0, ts, r, ns, h => by simp only [names] at h; cases h; rfl
  | f + 1, ts, r, ns, h => by
    simp only [names] at h
    split at h
    · rename_i n r1 hn
      cases hp : names f r1 with
      | mk ns1 r2 =>
      rw [hp] at h; cases h
      rw [List.map_cons, List.flatMap_cons, names_src f hp, (name_self hn).2.2, List.flatten_cons]
    · cases h; rfl
/-- an enum's record has the words of its declaration -/
theorem recE_src {n : W} {cs : List W} {w : UInt64} (hn : wd (chars n.tail) = n) (hc : (cs.map fun c => chars c.tail).flatMap wd = cs.flatten)
    (hw : w = WHE ∨ w = 116 ∨ w = 118) : (recE n cs w).src = [IND] ++ n ++ [w] ++ cs.flatten := by
  by_cases e : [IND] ++ n ++ [w] ++ cs.flatten = DotSpec.BOOL
  · simp only [Rec.src, recE, e, ite_true]
  · have q : (eqOf w).word = w := by rcases hw with rfl | rfl | rfl <;> decide
    simp only [Rec.src, recE, e, ite_false, hn, hc, q]

/-! ## what the parser reads -/
theorem reads_u : Reads [3] .uw := fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]
/-- a field's type may also be read as the list (`TyR.lst`), which is no shape of its own before a pair is built -/
def ReadsF (w : W) (sh : Sh) : Prop := ∃ a, trRes a = sh ∧ ∀ f rest, w.length < f → pTyAtom f (w.map tk ++ rest) = some (a, rest)
theorem Reads.f {w : W} {sh : Sh} (h : Reads w sh) : ReadsF w sh := ⟨.sh sh, rfl, h⟩
theorem reads_b : Reads [36] .bf := fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]
theorem reads_l : ReadsF [37, 38] .ls := ⟨.lst, rfl, fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]⟩
/-- fields with their words and shapes, up to the closing `)`; a single list field is left out where a shape is needed -/
theorem reads_sep : ∀ (l : List (W × Sh)), l ≠ [] → (∀ q ∈ l, ReadsF q.1 q.2) → ∀ f rest, (TypSpec.sep 16 (l.map (·.1))).length + 1 < f →
    ∃ a, trRes a = pairs (l.map (·.2)) ∧ pTy f ((TypSpec.sep 16 (l.map (·.1))).map tk ++ .k 7 :: rest) = some (a, .k 7 :: rest) ∧
      ((∀ q, l = [q] → Reads q.1 q.2) → a = .sh (pairs (l.map (·.2))))
  | [], h, _, _, _, _ => absurd rfl h
  | [q], _, h, f, rest, hf => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨a, a1, a2⟩ := h q (by simp)
    simp only [List.map_cons, List.map_nil, TypSpec.sep] at hf ⊢
    refine ⟨a, a1, by simp only [pTy, a2 f _ (by omega), Option.bind_some], fun H => ?_⟩
    have := (H q rfl) f (.k 7 :: rest) (by omega)
    rw [a2 f _ (by omega)] at this; injection this with this; injection this
  | q :: q2 :: l, _, h, f, rest, hf => by
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have ih := reads_sep (q2 :: l) (by simp) (fun x hx => h x (by simp [hx])) f rest
    obtain ⟨a, a1, a2⟩ := h q (by simp)
    simp only [List.map_cons] at ih hf ⊢
    rw [TypSpec.sep] at hf ⊢
    · simp only [List.length_append, List.length_cons, List.length_nil] at hf
      obtain ⟨b, b1, b2, -⟩ := ih (by omega)
      rw [List.map_append, List.map_append, List.append_assoc, List.append_assoc]
      refine ⟨.sh (.p (trRes a) (trRes b)), by show Sh.p (trRes a) (trRes b) = _; simp only [pairs, a1, b1], ?_, fun _ => by simp only [pairs, a1, b1]⟩
      simp only [pTy, a2 f _ (by omega), Option.bind_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, show tk 16 = .k 16 from rfl, b2]
    · simp
    · simp
theorem recOf_reads {n : W} {fs : List (W × Nat)} (h : ∀ q ∈ fs, ReadsF (tyW ss q.2) (fieldSh rs q.2) ∧ (q.2 ≠ 3 → Reads (tyW ss q.2) (fieldSh rs q.2))) (ne : fs ≠ []) (n3 : fs.map (·.2) ≠ [3]) : Reads (recOf rs ss n fs).words (recOf rs ss n fs).stands := by
  intro f rest hf
  simp only [recOf, mkS] at hf ⊢
  have e1 : (fs.map fun f => (tyW ss f.2, fieldSh rs f.2)).map (·.1) = fs.map fun f => tyW ss f.2 := by simp
  have e2 : (fs.map fun f => (tyW ss f.2, fieldSh rs f.2)).map (·.2) = fs.map fun f => fieldSh rs f.2 := by simp
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨a, -, this, sh⟩ := reads_sep (fs.map fun f => (tyW ss f.2, fieldSh rs f.2)) (by simpa using ne) (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (h q hq).1) f rest (by rw [e1]; simp at hf; omega)
  have sh := sh fun q hq => by
    obtain ⟨p, rfl⟩ : ∃ p, fs = [p] := by
      match fs, hq with
      | [p], _ => exact ⟨p, rfl⟩
      | [], e => cases e
      | _ :: _ :: _, e => simp at e
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hq; subst hq
    exact (h p (by simp)).2 fun e => n3 (by simp [e])
  subst sh
  rw [e1, e2] at this
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, show tk 6 = .k 6 from rfl, show tk 7 = .k 7 from rfl, pTyAtom, this, Option.bind_some]
theorem decls_reads (R : Rel rs ss) (G : ∀ r ∈ rs, Reads r.words r.stands) : ∀ (f : Nat) {ts r : W} {fs : List (W × Nat)}, decls ss f ts = some (fs, r) →
    ∀ q ∈ fs, ReadsF (tyW ss q.2) (fieldSh rs q.2) ∧ (q.2 ≠ 3 → Reads (tyW ss q.2) (fieldSh rs q.2))
  | 0, _, _, _, h => by cases h
  | f + 1, ts, r, fs, h => by
    simp only [decls] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨c, r1, h1, l, r2, h2, h⟩ := h
      split at h <;> cases h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · unfold fldTy at h1; split at h1
        · cases h1; exact ⟨reads_u.f, fun _ => reads_u⟩
        · cases h1; exact ⟨reads_b.f, fun _ => reads_b⟩
        · cases h1; exact ⟨reads_l, fun h => absurd rfl h⟩
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h1
          obtain ⟨T, r3, hT, c', hc, rfl, rfl⟩ := h1
          obtain ⟨c2, q, q1, -, q3⟩ := R.some hc
          simp only [fieldSh, q1, show ¬ c' = 2 by omega, show ¬ c' = 3 by omega, show ¬ c' < 4 by omega, ite_false, ← q3]
          have := G q (List.mem_of_getElem? q1); exact ⟨this.f, fun _ => this⟩
      · exact decls_reads R G f h2 q hq
    · cases h; simp

/-- **the walk of the types stage and the records** -/
theorem top_recs : ∀ (f : Nat) {rs : List Rec} {ss : List S} {ds : List D} {ts o : W}, Rel rs ss → (∀ r ∈ rs, Reads r.words r.stands) → top f ss ds ts = some o →
    ∃ new, (∀ g, ts.length < g → recs g rs ss ts = some (rs ++ new)) ∧ Lowered rs ts o (rs ++ new) ∧ (∀ g, ts.length < g → declared g ts = new.map fun r => wd r.name) ∧ ∀ r ∈ rs ++ new, Reads r.words r.stands
  | 0, _, _, _, _, _, _, _, h => by cases h
  | f + 1, rs, ss, ds, [], o, R, G, h => by
    simp only [top] at h; cases h
    refine ⟨[], fun g hg => ?_, by rw [List.append_nil]; exact .nil, fun g hg => ?_, by simpa using G⟩ <;>
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩ <;> simp [recs, declared, splitTok]
  | f + 1, rs, ss, ds, k :: ts, o, R, G, h => by
    simp only [top, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨n, r, hn, h⟩ := h
    obtain ⟨n1, -, n3⟩ := name_self hn
    split at h
    · cases h
    rename_i ok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at ok
    split at h
    · rename_i hk; subst hk
      split at h
      · cases h
      split at h
      · rename_i w r1
        split at h
        · cases h
        rename_i hw; simp only [ne_eq, Decidable.not_not] at hw; subst hw
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨fs, r2, hd, h⟩ := h
        split at h
        · cases h
        rename_i ne; rw [not_or] at ne
        obtain ⟨d1, d2⟩ := decls_src R _ hd
        have G' : ∀ r ∈ rs ++ [recOf rs ss n fs], Reads r.words r.stands := fun r hr => by
          rcases List.mem_append.1 hr with hr | hr
          · exact G r hr
          · rw [List.mem_singleton.1 hr]; exact recOf_reads (decls_reads R G _ hd) ne.1 ne.2
        have R' : Rel (rs ++ [recOf rs ss n fs]) (ss ++ [mkS ss n fs]) :=
          ⟨by simp only [List.map_append, R.name, List.map_cons, List.map_nil, recOf, n3, mkS], by simp only [List.map_append, R.words, List.map_cons, List.map_nil, recOf]⟩
        obtain ⟨new, g1, g2, g3, g4⟩ := top_recs f R' G' h
        have hl := d2.len
        have l1 : ts.length = n.length + (r1.length + 1) := by rw [n1, List.length_append]; rfl
        have e0 : splitTok (STR :: ts) = some ([STR], ts) := by simp [splitTok, STR]
        refine ⟨recOf rs ss n fs :: new, fun g hg => ?_, ?_, fun g hg => ?_, by simpa using g4⟩
        · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
          simp only [recs, e0, Option.bind_some, ite_true, hn, hd]
          rw [g1 g (by simp at hg; omega)]; simp
        · have src : (recOf rs ss n fs).src ++ r2 = STR :: ts := by
            simp only [Rec.src, recOf, n3]; rw [List.append_assoc _ _ r2, ← d1, n1]; simp
          rw [← src]
          refine .decl _ (fun q hq e => R.none (okVar_none ok.1) q hq (by rw [e]; exact n3)) ?_
          rw [show rs ++ recOf rs ss n fs :: new = rs ++ [recOf rs ss n fs] ++ new by simp]; exact g2
        · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
          simp only [declared, e0, true_or, ite_true, hn]
          rw [declared_eat (.name hn (.kw WHE (by decide) d2)) g3 g (by simp at hg; omega)]
          simp [recOf, n3]
      · cases h
    · split at h
      · rename_i hk; subst hk
        split at h
        · cases h
        split at h
        · rename_i w r1
          cases hp : names (r1.length + 1) r1 with
          | mk cs r2 =>
          rw [hp] at h; simp only at h
          split at h
          · cases h
          rename_i bad; simp only [not_or, not_and, Decidable.not_not, ne_eq] at bad
          have hw : w = WHE ∨ w = 116 ∨ w = 118 := by
            rcases Classical.em (w = WHE) with a | a
            · exact .inl a
            · rcases Classical.em (w = 116) with b | b
              · exact .inr (.inl b)
              · exact .inr (.inr (bad.1 a b))
          obtain ⟨d1, -, d2⟩ := names_hdr _ hp
          have G' : ∀ r ∈ rs ++ [recE n cs w], Reads r.words r.stands := fun r hr => by
            rcases List.mem_append.1 hr with hr | hr
            · exact G r hr
            · rw [List.mem_singleton.1 hr]; exact reads_u
          have R' : Rel (rs ++ [recE n cs w]) (ss ++ [mkE n cs (w != WHE)]) :=
            ⟨by simp only [List.map_append, R.name, List.map_cons, List.map_nil, recE, n3, mkE], by simp only [List.map_append, R.words, List.map_cons, List.map_nil, recE, mkE]⟩
          obtain ⟨new, g1, g2, g3, g4⟩ := top_recs f R' G' h
          have hl := d2.len
          have l1 : ts.length = n.length + (r1.length + 1) := by rw [n1, List.length_append]; rfl
          have e0 : splitTok (IND :: ts) = some ([IND], ts) := by simp [splitTok, IND]
          have e1 : ([IND] : W) ≠ [STR] := by decide
          refine ⟨recE n cs w :: new, fun g hg => ?_, ?_, fun g hg => ?_, by simpa using g4⟩
          · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
            simp only [recs, e0, Option.bind_some, e1, ite_false, ite_true, hn, hp]
            rw [g1 g (by simp at hg; omega)]; simp
          · have src : (recE n cs w).src ++ r2 = IND :: ts := by
              rw [recE_src n3 (names_src _ hp) hw, List.append_assoc _ _ r2, ← d1, n1]; simp
            rw [← src]
            refine .decl _ (fun q hq e => R.none (okVar_none ok.1) q hq (by rw [e]; exact n3)) ?_
            rw [show rs ++ recE n cs w :: new = rs ++ [recE n cs w] ++ new by simp]; exact g2
          · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
            simp only [declared, e0, or_true, ite_true, hn]
            rw [declared_eat (.name hn (.kw w (by rcases hw with rfl | rfl | rfl <;> decide) d2)) g3 g (by simp at hg; omega)]
            simp [recE, n3]
        · cases h
      split at h
      rotate_left
      · cases h
      rename_i hk; subst hk
      -- a def: its header `a`, its body, the rest `r'`
      have go : ∀ {a a' b b' r' o' : W} {ds' : List D}, r = a ++ b ++ r' → Header rs a a' → (b.head? = b'.head? ∧ (b.head? = some 9 ∨ b.head? = some 18)) → Eat r r' →
          top f ss ds' r' = some o' → o = [1] ++ n ++ a' ++ b' ++ o' →
          ∃ new, (∀ g, (1 :: ts).length < g → recs g rs ss (1 :: ts) = some (rs ++ new)) ∧ Lowered rs (1 :: ts) o (rs ++ new) ∧
            (∀ g, (1 :: ts).length < g → declared g (1 :: ts) = new.map fun r => wd r.name) ∧ ∀ r ∈ rs ++ new, Reads r.words r.stands := by
        intro a a' b b' r' o' ds' e1 H st E T e2
        obtain ⟨new, g1, g2, g3, g4⟩ := top_recs f R G T
        have E' : Eat (1 :: ts) r' := .kw 1 (by decide) (.name hn E)
        refine ⟨new, recs_eat E' g1, ?_, declared_eat E' g3, g4⟩
        have := Lowered.defn (n := n) H st g2
        rw [e2, show 1 :: ts = [1] ++ n ++ a ++ b ++ r' by rw [n1, e1]; simp]; exact this
      split at h
      · rename_i lp
        cases r with
        | nil => simp [isLp] at lp
        | cons k8 r =>
        have k8' : k8 = 8 := by unfold isLp at lp; split at lp <;> simp_all
        subst k8'
        simp only [List.tail_cons, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
        obtain ⟨cs, w, r2, h1, z, r3, h2, s, r4, h3, o', h4, rfl⟩ := h
        obtain ⟨a, a1, a2, a3⟩ := arrows_hdr R _ h1
        obtain ⟨c1, c2, c3, c5⟩ := clause_eat h2
        obtain ⟨c4, -, -, c6⟩ := clause_eat h3
        obtain ⟨b, hb⟩ := (c1.trans c4).suf
        have hb0 : b.head? = some 18 ∨ b = [] := by
          cases b with
          | nil => exact .inr rfl
          | cons x b => left; rw [hb] at c2; simpa using c2
        have hb1 : b.head? = some 18 := by
          rcases hb0 with h | rfl
          · exact h
          · exfalso; simp at hb; rw [hb] at c5; omega
        have hz : (z ++ s).head? = some 18 := by cases z with | nil => cases c3 | cons x z => simpa using c3
        exact go (a := [8] ++ a) (a' := [8] ++ w) (b := b) (b' := z ++ s) (r' := r4) (o' := o') (by rw [a1, hb]; simp) ((Header.kw 8 (by decide)).app a2)
          ⟨by rw [hb1, hz], .inr hb1⟩ (.kw 8 (by decide) ((a3.trans c1).trans c4)) h4 (by simp)
      · simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨bs, w, r1, h1, h⟩ := h
        split at h
        · simp only [Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨c, w', r3, h2, h⟩ := h
          split at h
          · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
            obtain ⟨o1, r5, h3, o', h4, rfl⟩ := h
            obtain ⟨b1, b2⟩ := body_eat h3
            obtain ⟨a, a1, a2, a3⟩ := binders_hdr R _ h1 b2
            obtain ⟨q, q1, q2, q3⟩ := ty_hdr R h2
            obtain ⟨b, hb⟩ := b1.suf
            exact go (a := a ++ [8] ++ q) (a' := w ++ [8] ++ w') (b := 9 :: b) (b' := 9 :: o1) (r' := r5) (o' := o') (by rw [a1, q1, hb]; simp) ((a2.app (.kw 8 (by decide))).app q2)
              ⟨rfl, .inl rfl⟩ (a3.trans (.kw 8 (by decide) (q3.trans (.kw 9 (by decide) b1)))) h4 (by simp)
          · cases h
        · cases h

/-! ## the text -/
theorem noTy_eat : ∀ (f : Nat) (ts : W), noTy f ts = true → Eat ts []
  | 0, _, h => by cases h
  | _ + 1, [], _ => .nil
  | f + 1, k :: ts, h => by
    simp only [noTy] at h
    split at h
    · cases h
    · rename_i a r e
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      exact .tok e (by constructor <;> (rintro rfl; exact h.1.1 (by decide))) (noTy_eat f r h.2)
theorem ds_eq (ws : W) : DsSpec.ds ws = (beforeTypes ws).bind tyDs := by simp only [DsSpec.ds, beforeTypes, Option.bind_assoc]

/-- **every program nano's front end accepts has its type records, and they describe it**.  PROVED FROM THE WORDS THE TYPES STAGE READS
(`beforeTypes`): that the lexer and the earlier stages leave the declarations of the text alone is tested (typerec.py, leanrec.py), not proved -/
theorem typeRecs_ok {src : List UInt8} {o : List (String × ExprSpec.X × ExprSpec.X)} (h : ExprSpec.emitXs src = .ok o) :
    ∃ rs, typeRecs src = some rs ∧ Describes rs src := by
  unfold ExprSpec.emitXs at h
  rcases h1 : ExprSpec.lexN src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : DsSpec.ds ws with _ | lo <;> rw [h2] at h <;> simp only at h
  · cases h
  clear h
  have h3 := h2; rw [ds_eq] at h3
  obtain ⟨ts, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have T : ∀ rs, recs (ts.length + 1) [] [] ts = some rs → typeRecs src = some rs := fun rs e => by simp [typeRecs, h1, h4, e]
  unfold tyDs at h5
  split at h5
  · rename_i n; cases h5
    have E := noTy_eat _ _ n
    refine ⟨[], T _ (recs_eat E (fun g hg => ?_) _ (by omega)), ⟨ws, lo, lo, h1, h4, h2, declared_eat E (fun g hg => ?_) _ (by omega), .inl ⟨rfl, rfl⟩⟩, by simp, by simp⟩ <;>
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩ <;> simp [recs, declared, splitTok]
  · obtain ⟨o', h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    obtain ⟨rs, g1, g2, g3, g4⟩ := top_recs (rs := []) _ ⟨rfl, rfl⟩ (by simp) h6
    rw [List.nil_append] at g1 g2 g4
    refine ⟨rs, T _ (g1 _ (by omega)), ⟨ws, ts, lo, h1, h4, h2, g3 _ (by omega), .inr ⟨o', _, g2, ⟨!occurs UID (ts.length + 1) ts && occurs UID (o'.length + 1) o', occurs BID (o'.length + 1) o', occurs LID (o'.length + 1) o', rfl⟩, ?_⟩⟩, g4, fun r _ => by cases r.encoding; rfl⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h7
    rw [← h7.2]; cases occurs UID (ts.length + 1) ts <;> cases occurs UID (o'.length + 1) o' <;> simp

/-! ## a program's input and output -/
open ExprSpec in
theorem emitAllL_last {ds : List DefI} : ∀ {as : List DefA} {i : Nat} {ns : List (List Nat)} {st : Sd} {o : List (String × X × X)}, emitAllL ds i ns as st = some o → as ≠ [] →
    ∃ di v, ds[i + (as.length - 1)]? = some di ∧ o.getLast? = some (nameS di.name, piX (mv di.cj di.params) (shTy di.res), v)
  | [], _, _, _, _, _, ne => absurd rfl ne
  | _ :: _, _, [], _, _, h, _ => by simp [emitAllL] at h
  | da :: as, i, n :: ns, st, o, h, _ => by
    simp only [emitAllL] at h
    split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨b, st1, st2, -, di, hd, t, v, he, rest, hr, h⟩ := h
    injection h with h; subst h
    by_cases e : as = []
    · subst e
      have hr' : rest = [] := by rw [emitAllL.eq_def] at hr; split at hr <;> simp_all
      subst hr'
      refine ⟨di, v, by simpa using hd, ?_⟩
      have ht : t = piX (mv di.cj di.params) (shTy di.res) := by
        unfold emitDef at he
        simp only [bind] at he
        split at he
        · split at he
          · cases he
          · simp only [Option.bind_eq_some_iff, Prod.exists] at he
            obtain ⟨_, _, _, _, _, _, he⟩ := he
            split at he <;> cases he; rfl
        · simp only [Option.bind_eq_some_iff, Prod.exists] at he
          obtain ⟨_, _, _, he⟩ := he
          split at he <;> cases he; rfl
      simp [ht]
    · obtain ⟨di', v', g1, g2⟩ := emitAllL_last hr e
      have : 0 < as.length := List.length_pos_iff.2 e
      refine ⟨di', v', by rw [← g1]; congr 1; simp; omega, ?_⟩
      cases rest with
      | nil => simp at g2
      | cons q rest => simpa using g2

open ExprSpec in
/-- **a program reads and writes bytes**: its main def `m` has the type `List UInt8 → List UInt8`, whatever types it declares.  So a
value of a user's type is never a program's input or output, and no encoding is needed -/
theorem main_bytes {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ v, o.getLast? = some ("m", .pi (.app (.c "List" [0]) (.c "UInt8" [])) (.app (.c "List" [0]) (.c "UInt8" [])), v) := by
  have C := emitXs_chk h
  unfold chkText at C
  split at C
  · cases C
  split at C
  · cases C
  split at C
  · cases C
  split at C
  · cases C
  rename_i ds as hp
  simp only [Bool.and_eq_true, beq_iff_eq] at C
  obtain ⟨⟨⟨⟨⟨-, -⟩, e⟩, -⟩, -⟩, m⟩ := C
  obtain ⟨d, hd, m⟩ := Option.map_eq_some_iff.1 m
  simp only [Prod.mk.injEq] at m
  obtain ⟨m1, m2, m3⟩ := m
  have ne : as ≠ [] := by
    rintro rfl
    have : ds.length = 0 := by
      obtain ⟨_, ⟨nw, e1, e2⟩, -⟩ := pDefs_shape _ _ _ _ _ _ hp
      rw [e1]; simpa using e2
    simp [List.eq_nil_of_length_eq_zero this] at hd
  obtain ⟨di, v, g1, g2⟩ := emitAllL_last e ne
  rw [Nat.zero_add, hd] at g1; injection g1 with g1; subst g1
  refine ⟨v, ?_⟩
  rw [g2, m1, m2, m3]; simp [mv, piX, shTy, psSh, nameS]

open ExprSpec in
/-- **the records beside a theorem**: what a theorem says about the term `o` of a program, with the records of its types.  Main/JointTypes.lean
applies it to nano's theorem -/
theorem with_types {src : List UInt8} {Q : List (String × X × X) → Prop} (h : ∃ o, emitXs src = .ok o ∧ Q o) :
    ∃ o rs, emitXs src = .ok o ∧ (typeRecs src = some rs ∧ Describes rs src) ∧ Q o := by
  obtain ⟨o, h1, h2⟩ := h
  obtain ⟨rs, h3⟩ := typeRecs_ok h1
  exact ⟨o, rs, h1, h3, h2⟩
end TypeRec
