/- Nano/Expr/TypeRecP: what is proved about the type records (`TypeRec.typeRecs`). -/
import Nano.Expr.TypeRec
import Nano.Lexer.TypSize
import Nano.Lexer.TypOpnd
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

theorem named_eat {c : Nat} {ts r : W} (h : named ss ts = some (c, r)) : Eat ts r := by
  unfold named at h
  split at h
  · split at h <;> cases h; exact .kw _ (by decide) (.kw _ (by decide) .nil)
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨T, r1, hT, c', -, h⟩ := h
    split at h <;> cases h; exact .kw _ (by decide) (.name hT .nil)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨T, r1, hT, c', -, rfl, rfl⟩ := h; exact .name hT .nil
theorem drop8_eat : ∀ r : W, Eat r (r.dropWhile (· == 8))
  | [] => .nil
  | k :: r => by
    rw [List.dropWhile_cons]; split
    · rename_i e; rw [beq_iff_eq.1 e]; exact .kw 8 (by decide) (drop8_eat r)
    · exact .nil
theorem fldEq_eat {c : Nat} {ts r : W} {i : Nat} {f : Fld} (h : fldEq ss c ts = some (i, f, r)) : Eat ts r := by
  simp only [fldEq, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨x, r1, h1, h⟩ := h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨_, _, _, _, _, rfl⟩ := h
    exact .name h1 (.kw 9 (by decide) .nil)
  · cases h
theorem fin_eat {s : St} {t d : Nat} {b : Bool} {w0 r0 w r : W} {s' : St} (h : ((done ss s t).map fun (w', s2) => (opn d b ++ w0 ++ shut b ++ w', s2, r0)) = some (w, s', r)) : r = r0 := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, _, _, _, _, h⟩ := h; exact h.symm
theorem fin2_eat {s : St} {t : Nat} {w0 r0 w r : W} {s' : St} (h : ((done ss s t).map fun (w', s2) => (w0 ++ w', s2, r0)) = some (w, s', r)) : r = r0 := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, _, _, _, _, h⟩ := h; exact h.symm
theorem arity_kw {k : UInt64} {n : Nat} (h : prim k = some n) : k ≠ STR ∧ k ≠ IND := by constructor <;> (rintro rfl; simp [prim, STR, IND] at h)

theorem arm_eat {env : List (W × Nat)} {c : Nat} : ∀ (f : Nat) {seen l : List Nat} {ts r : W}, arm ss env c f seen ts = some (l, r) → Eat ts r
  | 0, _, _, _, _, h => by cases h
  | f + 1, seen, l, ts, r, h => by
    simp only [arm, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, c', i, -, h⟩ := h
    have E := drop8_eat r1
    split at h
    · cases h
    split at h
    · rename_i e; rw [e] at E; cases h; exact .name h1 (E.trans (.kw 33 (by decide) .nil))
    · rename_i e; rw [e] at E; exact .name h1 (E.trans (.kw 18 (by decide) (arm_eat f h)))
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
          obtain ⟨c, r3, h3, H⟩ := H
          split at H
          · refine .name h1 (.kw 8 (by decide) ((named_eat h3).trans ?_))
            split at H
            · cases H; exact .kw 9 (by decide) .nil
            · split at H <;> (cases H; exact .kw 9 (by decide) .nil)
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
      · cases H
      split at H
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
    · split at H
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at H
        obtain ⟨_, _, _, _, _, rfl⟩ := H; exact .nil
      · split at H <;> cases H; exact .nil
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
/-- the records and the table of the types stage; an `Option T` stands after its `T`, `Option UInt64` before all others -/
structure Rel (rs : List Rec) (ss : List S) : Prop where
  name : rs.map (fun r => wd r.name) = ss.map (·.name)
  words : rs.map (·.words) = ss.map (·.type)
  opt : rs.map (·.isOption) = ss.map (·.opt)
  first : ∀ r, rs[0]? = some r → r.isOption = true → r.decl = .option .u64
  prev : ∀ (k : Nat) (r : Rec), rs[k + 1]? = some r → r.isOption = true → ∃ q, (rs[k]? = some q) ∧ (r.decl = .option (.named q.name))
variable {rs : List Rec}
theorem Rel.len (R : Rel rs ss) : rs.length = ss.length := by have := congrArg List.length R.name; simpa using this
theorem Rel.at (R : Rel rs ss) {k : Nat} {s : S} (h : ss[k]? = some s) : ∃ r, rs[k]? = some r ∧ wd r.name = s.name ∧ r.words = s.type ∧ r.isOption = s.opt := by
  have a := congrArg (·[k]?) R.name; have b := congrArg (·[k]?) R.words; have c := congrArg (·[k]?) R.opt
  simp only [List.getElem?_map, h, Option.map_some] at a b c
  cases e : rs[k]? with
  | none => rw [e] at a; cases a
  | some r => rw [e] at a b c; simp at a b c; exact ⟨r, rfl, a, b, c⟩
theorem Rel.some (R : Rel rs ss) {n : W} {c : Nat} (h : codeOf ss n = some c) : 6 ≤ c ∧ ∃ r, rs[c - 6]? = Option.some r ∧ wd r.name = n ∧ r.words = tyW ss c := by
  obtain ⟨h2, s, hs, e⟩ := codeOf_name h
  obtain ⟨r, e1, e2, e3, -⟩ := R.at hs
  exact ⟨h2, r, e1, e2.trans e, by simp [tyW, row, show ¬ c < 6 by omega, hs, e3]⟩
theorem Rel.none (R : Rel rs ss) {n : W} (h : codeOf ss n = none) : ∀ r ∈ rs, wd r.name ≠ n := by
  intro r hr e
  have : wd r.name ∈ ss.map (·.name) := R.name ▸ List.mem_map.2 ⟨r, hr, rfl⟩
  obtain ⟨s, hs, e2⟩ := List.mem_map.1 this
  simp only [codeOf, Option.map_eq_none_iff] at h
  have := List.findIdx?_eq_none_iff.1 h s (List.mem_reverse.2 hs); simp [e2, e] at this
/-- the row of an `Option` -/
theorem Rel.isO (R : Rel rs ss) {c : Nat} (h : isO ss c = true) : 6 ≤ c ∧ ∃ r, rs[c - 6]? = Option.some r ∧ r.isOption = true ∧ r.words = tyW ss c := by
  unfold TypSpec.isO at h; split at h
  · rename_i s hs
    have hc : 6 ≤ c := by unfold row at hs; split at hs <;> first | cases hs | omega
    have hs' : ss[c - 6]? = Option.some s := by simpa [row, show ¬ c < 6 by omega] using hs
    obtain ⟨r, e1, -, e3, e4⟩ := R.at hs'
    exact ⟨hc, r, e1, e4.trans h, by simp [tyW, hs, e3]⟩
  · cases h
theorem Rel.hasO (R : Rel rs ss) : hasO rs = TypSpec.isO ss 6 := by
  have a := congrArg (·[0]?) R.opt
  cases rs with
  | nil => cases ss with | nil => rfl | cons => simp at a
  | cons r rs => cases ss with | nil => simp at a | cons s ss => simpa [TypeRec.hasO, TypSpec.isO, row] using a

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
/-- a type's name, or `Option` of it -/
theorem named_rec (R : Rel rs ss) {c : Nat} {ts r : W} (h : named ss ts = some (c, r)) :
    ∃ w q, ts = w ++ r ∧ 6 ≤ c ∧ rs[c - 6]? = some q ∧ q.Written w ∧ q.words = tyW ss c := by
  unfold named at h
  split at h
  · split at h <;> cases h
    rename_i r e
    obtain ⟨h4, q, e1, e2, e3⟩ := R.isO e
    exact ⟨[121, 3], q, rfl, h4, e1, .inr ⟨_, R.first q e1 e2, rfl⟩, e3⟩
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨T, r1, hT, c', hc, h⟩ := h
    split at h <;> cases h
    rename_i e
    obtain ⟨h4, q, q1, q2, -⟩ := R.some hc
    obtain ⟨-, p, e1, e2, e3⟩ := R.isO e
    obtain ⟨k, rfl⟩ : ∃ k, c' = k + 6 := ⟨c' - 6, by omega⟩
    rw [show k + 6 + 1 - 6 = k + 1 by omega] at e1; rw [Nat.add_sub_cancel] at q1
    obtain ⟨q', g1, g2⟩ := R.prev k p e1 e2
    rw [q1] at g1; injection g1 with g1; subst g1
    exact ⟨121 :: T, p, by rw [List.cons_append, ← (name_self hT).1], by omega, by rw [show k + 6 + 1 - 6 = k + 1 by omega]; exact e1, .inr ⟨_, g2, by rw [FieldTy.words, q2]; rfl⟩, e3⟩
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨T, r1, hT, c', hc, rfl, rfl⟩ := h
    obtain ⟨h4, q, q1, q2, q3⟩ := R.some hc
    exact ⟨T, q, (name_self hT).1, h4, q1, .inl q2.symm, q3⟩
theorem Header.app {a a' b b' : W} (h : Header rs a a') (g : Header rs b b') : Header rs (a ++ b) (a' ++ b') := by
  induction h with
  | nil => exact g
  | same t n _ ih => rw [List.append_assoc, List.append_assoc]; exact .same t n ih
  | type m w _ ih => rw [List.append_assoc, List.append_assoc]; exact .type m w ih
theorem Header.kw (k : UInt64) (h : (k != 5 && k != 14 && k != 121) = true) : Header rs [k] [k] := by
  simp at h
  exact .same (a := [k]) (h := []) (h' := []) (by simp [splitTok, h.1.1, h.1.2]) ⟨by simpa [OPW] using h.2, fun r _ e => by have := congrArg List.length e; simp [wd] at this⟩ .nil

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
        exact ⟨by rw [g1]; rfl, (Header.kw k (by simp only [Bool.and_eq_true, bne_iff_ne] at hk' ⊢; exact ⟨hk'.1.1, by rintro rfl; revert hk; decide⟩)).app g2, .kw k hk' g3⟩
      · cases h; exact ⟨rfl, .nil, .nil⟩
theorem ty_hdr (R : Rel rs ss) {ts w r : W} {c : Nat} (h : ty ss ts = some (c, w, r)) : ∃ a, ts = a ++ r ∧ Header rs a w ∧ Eat ts r := by
  unfold ty at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨c', r', hc, rfl, rfl, rfl⟩ := h
    obtain ⟨n, q, e, -, q1, q2, q3⟩ := named_rec R hc
    have := Header.type (rs := rs) (List.mem_of_getElem? q1) q2 .nil
    rw [q3, List.append_nil, List.append_nil] at this
    exact ⟨n, e, this, named_eat hc⟩
  · cases hp : plainTy 0 ts with
    | mk w1 r1 =>
    rw [hp] at h; simp only at h
    split at h <;> cases h
    exact ⟨_, plain_hdr ts 0 hp⟩
theorem name_ne {ts n r : W} (h : TypSpec.name ts = some (n, r)) : n ≠ [OPW] := by
  simp only [TypSpec.name, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, b, h1, h2⟩ := h
  split at h2 <;> cases h2
  rename_i e; rintro rfl; revert e; decide
theorem names_hdr : ∀ (f : Nat) {ts r : W} {ns : List W}, names f ts = (ns, r) → ts = ns.flatten ++ r ∧ (∀ n ∈ ns, (splitTok n = some (n, [])) ∧ (n ≠ [OPW])) ∧ Eat ts r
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
      exact ⟨by rw [a1, g1]; simp, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact ⟨a2, name_ne hn⟩; exact g2 x hx, .name hn g3⟩
    · cases h; exact ⟨rfl, by simp, .nil⟩
theorem flat_hdr : ∀ (ns : List W), (∀ n ∈ ns, (splitTok n = some (n, [])) ∧ (n ≠ [OPW])) → (∀ n ∈ ns, ∀ r ∈ rs, wd r.name ≠ n) → Header rs ns.flatten ns.flatten
  | [], _, _ => .nil
  | n :: ns, h, g => by
    rw [List.flatten_cons]; exact .same (h n (by simp)).1 ⟨(h n (by simp)).2, g n (by simp)⟩ (flat_hdr ns (fun x hx => h x (by simp [hx])) fun x hx => g x (by simp [hx]))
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
/-- a field's type may also be read as the list (`TyR.lst`), which is no shape of its own before a pair is built -/
def ReadsF (w : W) (sh : Sh) : Prop := ∃ a, trRes a = sh ∧ ∀ f rest, w.length < f → pTyAtom f (w.map tk ++ rest) = some (a, rest)
theorem Reads.f {w : W} {sh : Sh} (h : Reads w sh) : ReadsF w sh := ⟨.sh sh, rfl, h⟩
theorem reads_u : Reads [3] .uw := fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]
theorem reads_b : Reads [36] .bf := fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]
theorem reads_n : Reads [35] .nt := fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]
theorem reads_8 : Reads [38] .b8 := fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]
theorem reads_l : ReadsF [37, 38] .ls := ⟨.lst, rfl, fun f rest h => by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at h; omega⟩
  simp [tk, pTyAtom]⟩
/-- the parser reads the words of the type `c` as the shape in the records -/
def FldOk (rs : List Rec) (ss : List S) (c : Nat) : Prop := ReadsF (tyW ss c) (fieldSh rs c) ∧ (c ≠ 3 → Reads (tyW ss c) (fieldSh rs c))
theorem fldOk_u : FldOk rs ss 1 := ⟨reads_u.f, fun _ => reads_u⟩
theorem named_words {ts r : W} {c : Nat} (h : named ss ts = some (c, r)) : ts = (fieldTy ts).words ++ r := by
  unfold named at h
  split at h
  · split at h <;> cases h; rfl
  · rename_i r0 e0
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨T, r1, hT, c', -, h⟩ := h
    split at h <;> cases h
    obtain ⟨t1, -, t3⟩ := name_self hT
    have : fieldTy (121 :: r0) = .option (.named (chars T.tail)) := by
      unfold fieldTy; split <;> simp_all
    rw [this, FieldTy.words, FieldTy.words, t3, t1]; rfl
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨T, r1, hT, c', -, rfl, rfl⟩ := h
    obtain ⟨t1, -, t3⟩ := name_self hT
    have h14 : ts.head? = some 14 := by
      simp only [TypSpec.name, Option.bind_eq_some_iff, Prod.exists] at hT
      obtain ⟨a, b, h1, h2⟩ := hT
      split at h2 <;> cases h2; rename_i e
      rw [t1, List.head?_append, e]; rfl
    have : fieldTy ts = .named (chars T.tail) := by
      unfold fieldTy; split <;> first | (simp at h14; done) | rw [hT]
    rw [this, FieldTy.words, t3]; exact t1
/-- a field's type: its words, and how the parser reads the words that stand for it -/
theorem fldTy_rec (R : Rel rs ss) (G : ∀ r ∈ rs, Reads r.words r.stands) {ts r : W} {c : Nat} (h : fldTy ss ts = some (c, r)) :
    ts = (fieldTy ts).words ++ r ∧ Eat ts r ∧ FldOk rs ss c := by
  unfold fldTy at h; split at h
  · cases h; exact ⟨rfl, .kw 3 (by decide) .nil, fldOk_u⟩
  · cases h; exact ⟨rfl, .kw 35 (by decide) .nil, reads_n.f, fun _ => reads_n⟩
  · cases h; exact ⟨rfl, .kw 36 (by decide) .nil, reads_b.f, fun _ => reads_b⟩
  · cases h; exact ⟨rfl, .kw 37 (by decide) (.kw 38 (by decide) .nil), reads_l, fun h => absurd rfl h⟩
  · cases h; exact ⟨rfl, .kw 4 (by decide) .nil, reads_l, fun h => absurd rfl h⟩
  · cases h; exact ⟨rfl, .kw 38 (by decide) .nil, reads_8.f, fun _ => reads_8⟩
  · obtain ⟨-, q, -, h4, q1, -, q3⟩ := named_rec R h
    refine ⟨named_words h, named_eat h, ?_⟩
    have := G q (List.mem_of_getElem? q1)
    unfold FldOk
    simp only [fieldSh, q1, show ¬ c = 2 by omega, show ¬ c = 3 by omega, show ¬ c = 4 by omega, show ¬ c = 5 by omega, show ¬ c < 6 by omega, ite_false, ← q3]
    exact ⟨this.f, fun _ => this⟩

/-- what the types stage keeps of the fields -/
def low (fs : List (W × FieldTy × Nat)) : List (W × Nat) := fs.map fun f => (f.1, f.2.2)
theorem decls_src (R : Rel rs ss) (G : ∀ r ∈ rs, Reads r.words r.stands) : ∀ (f : Nat) {ts r : W} {l : List (W × Nat)}, decls ss f ts = some (l, r) →
    ∃ fs, readFields ss f ts = some (fs, r) ∧ l = low fs ∧ ts = (fs.map fun f => (chars f.1.tail, f.2.1)).flatMap fieldW ++ r ∧ Eat ts r ∧ ∀ q ∈ l, FldOk rs ss q.2
  | 0, _, _, _, h => by cases h
  | f + 1, ts, r, l, h => by
    simp only [decls] at h
    split at h
    · rename_i x r0 hx
      obtain ⟨x1, -, x3⟩ := name_self hx
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨c, r1, h1, l1, r2, h2, h⟩ := h
      split at h <;> cases h
      obtain ⟨fs, g0, rfl, g1, g2, g3⟩ := decls_src R G f h2
      obtain ⟨t1, t2, t3⟩ := fldTy_rec R G h1
      refine ⟨(x, fieldTy r0, c) :: fs, by simp only [readFields, hx, h1, g0, Option.bind_some, Option.map_some], rfl, ?_, .name hx (.kw 8 (by decide) (t2.trans g2)), fun q hq => ?_⟩
      · rw [List.map_cons, List.flatMap_cons, fieldW, x3, x1]
        conv => lhs; rw [t1, g1]
        simp only [List.append_assoc]; rfl
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact t3
        · exact g3 q hq
    · rename_i hn; cases h
      refine ⟨[], ?_, rfl, rfl, .nil, by simp⟩
      unfold readFields; split
      · rename_i e; exact absurd e (hn _ _)
      · rfl
theorem two_src : ∀ (f : Nat) {ts r : W} {l : List W}, two ss f ts = some (l, r) →
    ∃ xs, readPairs f ts = (xs, r) ∧ l = xs.map (·.2) ∧ ts = (xs.map fun x => (chars x.1.tail, chars x.2.tail)).flatMap (fun x => wd x.1 ++ wd x.2) ++ r ∧ Eat ts r
  | 0, _, _, _, h => by cases h
  | f + 1, ts, r, l, h => by
    simp only [two] at h
    split at h
    · rename_i a r0 ha
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨x, r1, hx, h⟩ := h
      split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨l1, r2, h2, rfl, rfl⟩ := h
        obtain ⟨xs, g0, rfl, g1, g2⟩ := two_src f h2
        obtain ⟨a1, -, a3⟩ := name_self ha; obtain ⟨x1, -, x3⟩ := name_self hx
        refine ⟨(a, x) :: xs, by simp only [readPairs, ha, hx, g0], rfl, ?_, .name ha (.name hx g2)⟩
        rw [List.map_cons, List.flatMap_cons, a3, x3]
        conv => lhs; rw [a1, x1, g1]
        simp
      · cases h
    · rename_i hn; cases h; exact ⟨[], by simp only [readPairs, hn], rfl, rfl, .nil⟩
/-- a group as the record has it -/
def grp (g : List (W × W) × FieldTy × Nat) : Group := ⟨g.1.map fun x => (chars x.1.tail, chars x.2.tail), g.2.1⟩
theorem cflds_src (R : Rel rs ss) (G : ∀ r ∈ rs, Reads r.words r.stands) : ∀ (f : Nat) {ts r : W} {l : List (W × Nat)}, cflds ss f ts = some (l, r) →
    ∃ gs, readGroups ss f ts = some (gs, r) ∧ l = flat gs ∧ ts = (gs.map grp).flatMap groupW ++ r ∧ Eat ts r ∧ ∀ q ∈ l, FldOk rs ss q.2
  | 0, _, _, _, h => by cases h
  | f + 1, ts, r, l, h => by
    unfold cflds at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨xs, r0, h0, h⟩ := h
      obtain ⟨ps, p0, rfl, p1, p2⟩ := two_src _ h0
      split at h
      · rename_i r1
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨c, r2, h1, h⟩ := h
        obtain ⟨t1, t2, t3⟩ := fldTy_rec R G h1
        split at h
        · rename_i r3
          split at h
          · cases h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨l1, r4, h2, rfl, rfl⟩ := h
          obtain ⟨gs, g0, rfl, g1, g2, g3⟩ := cflds_src R G f h2
          refine ⟨(ps, fieldTy r1, c) :: gs, by simp only [readGroups, p0, h1, g0, Option.bind_some, Option.map_some], by simp [flat], ?_,
            .kw 6 (by decide) (p2.trans (.kw 8 (by decide) (t2.trans (.kw 7 (by decide) g2)))), fun q hq => ?_⟩
          · rw [List.map_cons, List.flatMap_cons, groupW, grp]
            conv => lhs; rw [p1, t1, g1]
            simp
          · rcases List.mem_append.1 hq with hq | hq
            · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; exact t3
            · exact g3 q hq
        · cases h
      · cases h
    · rename_i hn; cases h
      refine ⟨[], ?_, rfl, rfl, .nil, by simp⟩
      unfold readGroups; split
      · rename_i e; cases e
      · rename_i e; exact absurd rfl (hn _)
      · rfl
/-- what the types stage keeps of the constructors -/
def lowC (cs : List (W × List (List (W × W) × FieldTy × Nat))) : List (W × List (W × Nat)) := cs.map fun c => (c.1, flat c.2)
def recC (cs : List (W × List (List (W × W) × FieldTy × Nat))) : List (List UInt64 × List Group) := cs.map fun c => (chars c.1.tail, c.2.map grp)
theorem ctrF_src (R : Rel rs ss) (G : ∀ r ∈ rs, Reads r.words r.stands) : ∀ (f : Nat) {ts r : W} {l : List (W × List (W × Nat))}, ctrF ss f ts = some (l, r) →
    ∃ cs, readCtors ss f ts = some (cs, r) ∧ l = lowC cs ∧ ts = (recC cs).flatMap ctorW ++ r ∧ (∀ c ∈ cs, wd (chars c.1.tail) = c.1) ∧ Eat ts r ∧ ∀ c ∈ l, ∀ q ∈ c.2, FldOk rs ss q.2
  | 0, _, _, _, h => by cases h
  | f + 1, ts, r, l, h => by
    simp only [ctrF] at h
    split at h
    · rename_i c r0 hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨l1, r1, h1, l2, r2, h2, rfl, rfl⟩ := h
      obtain ⟨c1, -, c3⟩ := name_self hc
      obtain ⟨gs, g0, rfl, g1, g2, g3⟩ := cflds_src R G _ h1
      obtain ⟨cs, k0, rfl, k1, k2, k3, k4⟩ := ctrF_src R G f h2
      refine ⟨(c, gs) :: cs, by simp only [readCtors, hc, g0, k0, Option.bind_some, Option.map_some], rfl, ?_, fun x hx => ?_, .name hc (g2.trans k3), fun x hx => ?_⟩
      · rw [recC, List.map_cons, List.flatMap_cons, ctorW, c3]
        conv => lhs; rw [c1, g1, k1]
        simp [recC]
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact c3
        · exact k2 x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact g3
        · exact k4 x hx
    · rename_i hn; cases h; exact ⟨[], by simp only [readCtors, hn], rfl, rfl, by simp, .nil, by simp⟩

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

/-- the record of a type with constructors has the words of its declaration -/
theorem recI_src {n : W} {cs : List (W × List (List (W × W) × FieldTy × Nat))} {w : UInt64} (hn : wd (chars n.tail) = n) (hc : ∀ c ∈ cs, wd (chars c.1.tail) = c.1)
    (hw : w = WHE ∨ w = 116 ∨ w = 118) : (recI rs ss n cs w).src = [IND] ++ n ++ [w] ++ (recC cs).flatMap ctorW := by
  have q : (eqOf w).word = w := by rcases hw with rfl | rfl | rfl <;> decide
  by_cases h0 : cs.all (·.2.isEmpty) = true
  · have a : (recC cs).flatMap ctorW = (cs.map (·.1)).flatten := by
      clear q; induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h0
        rw [recC, List.map_cons, List.flatMap_cons, List.map_cons, List.flatten_cons, ← ih (fun x hx => hc x (by simp [hx])) h0.2, ctorW, hc c (by simp), h0.1]; simp [recC]
    have b : (cs.map fun c => chars c.1.tail).flatMap wd = (cs.map (·.1)).flatten := by
      clear q a h0; induction cs with
      | nil => rfl
      | cons c cs ih => rw [List.map_cons, List.flatMap_cons, List.map_cons, List.flatten_cons, ih fun x hx => hc x (by simp [hx]), hc c (by simp)]
    by_cases e : [IND] ++ n ++ [w] ++ (cs.map (·.1)).flatten = DotSpec.BOOL
    · simp only [Rec.src, recI, h0, e, ite_true, a]
    · simp only [Rec.src, recI, h0, e, ite_false, ite_true, a, hn, b, q]
  · simp only [Rec.src, recI, h0, hn, q, ite_false, Bool.false_eq_true]; rfl

/-! ## what the parser reads -/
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
/-- a pair of fields with their words and shapes -/
theorem reads_pair {l : List (W × Sh)} (h : ∀ q ∈ l, ReadsF q.1 q.2) (ne : l ≠ []) (one : ∀ q, l = [q] → Reads q.1 q.2) : Reads ([6] ++ TypSpec.sep 16 (l.map (·.1)) ++ [7]) (pairs (l.map (·.2))) := by
  intro f rest hf
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨a, -, this, sh⟩ := reads_sep l ne h f rest (by simp at hf; omega)
  have sh := sh one
  subst sh
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, show tk 6 = .k 6 from rfl, show tk 7 = .k 7 from rfl, pTyAtom, this, Option.bind_some]
theorem mkS_reads {n : W} {fs : List (W × Nat)} (h : ∀ q ∈ fs, FldOk rs ss q.2) (ne : fs ≠ []) (n3 : fs.map (·.2) ≠ [3]) : Reads (mkS ss n fs).type (pairs (fs.map fun f => fieldSh rs f.2)) := by
  have := reads_pair (l := fs.map fun f => (tyW ss f.2, fieldSh rs f.2)) (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact (h q hq).1) (by simpa using ne) fun q hq => by
    obtain ⟨p, rfl⟩ : ∃ p, fs = [p] := by
      match fs, hq with
      | [p], _ => exact ⟨p, rfl⟩
      | [], e => cases e
      | _ :: _ :: _, e => simp at e
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hq; subst hq
    exact (h p (by simp)).2 fun e => n3 (by simp [e])
  rw [List.map_map, List.map_map] at this
  exact this
theorem recO_reads {t : FieldTy} {w : W} {sh : Sh} (h : Reads w sh) : Reads (recO t w sh).words (recO t w sh).stands := by
  have := reads_pair (l := [([3], .uw), (w, sh)]) (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact reads_u.f; exact h.f) (by simp) (fun q e => by simp at e)
  simpa [recO, TypSpec.sep, pairs] using this
theorem recI_reads {n : W} {cs : List (W × List (List (W × W) × FieldTy × Nat))} {w : UInt64} (h : ∀ c ∈ lowC cs, ∀ q ∈ c.2, FldOk rs ss q.2) :
    Reads (recI rs ss n cs w).words (recI rs ss n cs w).stands := by
  unfold recI ctrT; dsimp only
  by_cases e : (cs.map fun c => (c.1, flat c.2)).all (·.2.isEmpty) = true
  · simp only [e, ite_true]; exact reads_u
  · simp only [e, ite_false, Bool.false_eq_true]
    refine mkS_reads (n := n) (fun q hq => ?_) (by simp) (fun x => ?_)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact fldOk_u
      · obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq; exact h c hc q hq
    · simp at x

/-! ## a new type -/
theorem mkO_type {c : Nat} {s : S} (h : row ss c = some s) : (mkO ss c).type = [6, 3, 16] ++ s.type ++ [7] := by
  have a : tyW ss c = s.type := by simp [tyW, h]
  have b : tyW ss 1 = [3] := rfl
  simp [mkO, mkM, mkS, a, b, TypSpec.sep]
/-- the table of the types stage with a new type, and with the `Option` of it -/
theorem Rel.add (R : Rel rs ss) {r : Rec} {s : S} (hn : wd r.name = s.name) (hw : r.words = s.type) (ho : r.isOption = false) (hs : s.opt = false) :
    Rel (rs ++ r.withO rs) (addT ss s) := by
  have R1 : Rel (rs ++ [r]) (ss ++ [s]) := by
    refine ⟨by simp [R.name, hn], by simp [R.words, hw], by simp [R.opt, ho, hs], fun q hq e => ?_, fun k q hq e => ?_⟩
    · cases rs with
      | nil => simp at hq; subst hq; rw [ho] at e; cases e
      | cons a rs => exact R.first q hq e
    · by_cases hk : k + 1 < rs.length
      · rw [List.getElem?_append_left hk] at hq
        obtain ⟨p, p1, p2⟩ := R.prev k q hq e
        exact ⟨p, by rw [List.getElem?_append_left (by omega)]; exact p1, p2⟩
      · rw [List.getElem?_append_right (by omega)] at hq
        have : k + 1 - rs.length = 0 := by
          cases z : k + 1 - rs.length with
          | zero => rfl
          | succ m => rw [z] at hq; simp at hq
        rw [this] at hq; simp at hq; subst hq; rw [ho] at e; cases e
  unfold Rec.withO addT; dsimp only; rw [R.hasO]
  by_cases h : TypSpec.isO ss 6 = true
  · simp only [h, ite_true]
    rw [show rs ++ [r, recO (.named r.name) r.words r.stands] = (rs ++ [r]) ++ [recO (.named r.name) r.words r.stands] by simp]
    have ht : (mkO (ss ++ [s]) (ss.length + 6)).type = [6, 3, 16] ++ s.type ++ [7] := mkO_type row_new
    refine ⟨by rw [List.map_append, R1.name, List.map_append (l₁ := ss ++ [s])]; rfl, by rw [List.map_append, R1.words, List.map_append (l₁ := ss ++ [s])]; simp [ht, recO, hw], by rw [List.map_append, R1.opt, List.map_append (l₁ := ss ++ [s])]; rfl, fun q hq e => ?_, fun k q hq e => ?_⟩
    · rw [List.getElem?_append_left (by simp)] at hq; exact R1.first q hq e
    · by_cases hk : k + 1 < (rs ++ [r]).length
      · rw [List.getElem?_append_left hk] at hq
        obtain ⟨p, p1, p2⟩ := R1.prev k q hq e
        exact ⟨p, by rw [List.getElem?_append_left (by omega)]; exact p1, p2⟩
      · rw [List.getElem?_append_right (by omega)] at hq
        have z : k + 1 - (rs ++ [r]).length = 0 := by
          cases z : k + 1 - (rs ++ [r]).length with
          | zero => rfl
          | succ m => rw [z] at hq; simp at hq
        rw [z] at hq; simp at hq; subst hq
        simp only [List.length_append, List.length_cons, List.length_nil] at hk z
        exact ⟨r, by rw [show k = rs.length by omega]; simp, rfl⟩
  · simp only [h, ite_false, Bool.false_eq_true]; exact R1
theorem withO_reads (G : ∀ r ∈ rs, Reads r.words r.stands) {r : Rec} (h : Reads r.words r.stands) : ∀ q ∈ rs ++ r.withO rs, Reads q.words q.stands := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact G q hq
  · unfold Rec.withO at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h
    · split at hq
      · rw [List.mem_singleton.1 hq]; exact recO_reads h
      · cases hq
theorem withO_names {r : Rec} (h : r.isOption = false) : ((r.withO rs).filter (!·.isOption)).map (fun r => wd r.name) = [wd r.name] := by
  have o : (recO (.named r.name) r.words r.stands).isOption = true := rfl
  unfold Rec.withO; split <;> simp [h, o]
/-- the identities on a new type and on its `Option` -/
theorem defT_ids (R : Rel rs ss) {r : Rec} {s : S} (hn : wd r.name = s.name) (hw : r.words = s.type) (ho : r.isOption = false) (hs : s.opt = false) (t : W) : Idents (r.withO rs) (defT ss s t) := by
  have R1 := R.add hn hw ho hs
  have i1 : tid (ss ++ [s]) (ss.length + 6) = r.idName := by
    have : r.idName = [14, 1, 64, 1, 58] ++ (wd r.name).drop 1 := by
      unfold Rec.idName; split <;> first | rfl | (rename_i e; simp [Rec.isOption, e] at ho)
    simp [tid, TypSpec.isO, row_new, hs, this, hn]
  have t1 : tdef (ss ++ [s]) (ss.length + 6) t = r.ident ∨ tdef (ss ++ [s]) (ss.length + 6) t = [] := by
    unfold tdef; split
    · left; rw [i1, Rec.ident, hw]; simp [tyW, row_new]
    · exact .inr rfl
  unfold defT Rec.withO; dsimp only; rw [R.hasO]
  by_cases h : TypSpec.isO ss 6 = true
  · simp only [h, ite_true]
    let q := recO (.named r.name) r.words r.stands
    have t2 : tdef (addT ss s) (ss.length + 6 + 1) t = q.ident ∨ tdef (addT ss s) (ss.length + 6 + 1) t = [] := by
      have ha : addT ss s = (ss ++ [s]) ++ [mkO (ss ++ [s]) (ss.length + 6)] := by simp [addT, h]
      have r2 : row (addT ss s) (ss.length + 6 + 1) = some (mkO (ss ++ [s]) (ss.length + 6)) := by
        rw [ha]; have := row_new (ss := ss ++ [s]) (s := mkO (ss ++ [s]) (ss.length + 6)); rwa [List.length_append, List.length_singleton, Nat.add_right_comm] at this
      have r1 : row (addT ss s) (ss.length + 6) = some s := by rw [ha, row_old (by simp), row_new]
      have ht : (mkO (ss ++ [s]) (ss.length + 6)).type = [6, 3, 16] ++ s.type ++ [7] := mkO_type row_new
      have i2 : tid (addT ss s) (ss.length + 6 + 1) = q.idName := by
        simp only [tid, TypSpec.isO, r2, show (mkO (ss ++ [s]) (ss.length + 6)).opt = true from rfl, ite_true, show ¬ ss.length + 6 + 1 = 5 by omega, ite_false, Nat.add_sub_cancel, r1, ← hn]
        rfl
      unfold tdef; split
      · left; rw [i2, Rec.ident]; simp only [tyW, r2, ht, ← hw]; rfl
      · exact .inr rfl
    have ids : ∀ {a b : W}, (a = r.ident ∨ a = []) → (b = q.ident ∨ b = []) → Idents [r, q] (a ++ b) := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨[r, q], .refl _, by simp⟩
      · exact ⟨[r], by simp, by simp⟩
      · exact ⟨[q], by simp, by simp⟩
      · exact ⟨[], by simp, by simp⟩
    refine ids ?_ t2
    split
    · exact .inr rfl
    · exact t1
  · simp only [h, ite_false, Bool.false_eq_true, List.append_nil]
    split
    · exact ⟨[], by simp, by simp⟩
    · rcases t1 with e | e <;> rw [e]
      · exact ⟨[r], .refl _, by simp⟩
      · exact ⟨[], by simp, by simp⟩

/-- **the walk of the types stage and the records** -/
theorem top_recs : ∀ (f : Nat) {rs : List Rec} {ss : List S} {ds : List D} {ts o : W}, Rel rs ss → (∀ r ∈ rs, Reads r.words r.stands) → top f ss ds ts = some o →
    ∃ new, (∀ g, ts.length < g → recs g rs ss ts = some (rs ++ new)) ∧ Lowered rs ts o (rs ++ new) ∧
      (∀ g, ts.length < g → declared g ts = (new.filter (!·.isOption)).map fun r => wd r.name) ∧ ∀ r ∈ rs ++ new, Reads r.words r.stands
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
    -- a new type: its row `s`, its record `q`, its words up to `r2`
    have add : ∀ {s : S} {q : Rec} {r2 o' : W}, wd q.name = s.name → s.name = n → q.words = s.type → q.isOption = false → s.opt = false → Reads q.words q.stands →
        k = STR ∨ k = IND → q.src ++ r2 = k :: ts → Eat r r2 → top f (addT ss s) ds r2 = some o' → (∀ g x, recs g (rs ++ q.withO rs) (addT ss s) r2 = some x → recs (g + 1) rs ss (k :: ts) = some x) →
        ∃ new, (∀ g, (k :: ts).length < g → recs g rs ss (k :: ts) = some (rs ++ new)) ∧ Lowered rs (k :: ts) (defT ss s r2 ++ o') (rs ++ new) ∧
          (∀ g, (k :: ts).length < g → declared g (k :: ts) = (new.filter (!·.isOption)).map fun r => wd r.name) ∧ ∀ r ∈ rs ++ new, Reads r.words r.stands := by
      intro s q r2 o' h1 h2 h3 h4 h5 h6 hk src E T step
      obtain ⟨new, g1, g2, g3, g4⟩ := top_recs f (R.add h1 h3 h4 h5) (withO_reads G h6) T
      have hl := E.len
      have l1 : ts.length = n.length + r.length := by rw [n1, List.length_append]
      have e0 : splitTok (k :: ts) = some ([k], ts) := by rcases hk with rfl | rfl <;> simp [splitTok, STR, IND]
      refine ⟨q.withO rs ++ new, fun g hg => ?_, ?_, fun g hg => ?_, by rw [← List.append_assoc]; exact g4⟩
      · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        exact step g _ (by rw [g1 g (by simp at hg; omega), List.append_assoc])
      · rw [← src]
        refine .decl q (fun p hp e => R.none (okVar_none ok.1) p hp (by rw [e, h1, h2])) (defT_ids R h1 h3 h4 h5 r2) ?_
        rw [← List.append_assoc]; exact g2
      · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        have : ([k] : W) = [STR] ∨ ([k] : W) = [IND] := by rcases hk with rfl | rfl <;> simp
        simp only [declared, e0, this, ite_true, hn]
        rw [declared_eat (.name hn E) g3 g (by simp at hg; omega), List.filter_append, List.map_append, withO_names h4, h1, h2]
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
        obtain ⟨l, r2, hd, h⟩ := h
        split at h
        · cases h
        rename_i ne; rw [not_or] at ne
        obtain ⟨fs, d0, rfl, d1, d2, d3⟩ := decls_src R G _ hd
        obtain ⟨o', T, rfl⟩ := Option.map_eq_some_iff.1 h
        refine add (q := recOf rs ss n fs) n3 rfl rfl rfl rfl (by have := mkS_reads (n := n) d3 ne.1 ne.2; simpa [low, recOf, List.map_map, Function.comp_def] using this) (.inl rfl) ?_ (.kw WHE (by decide) d2) T fun g x e => ?_
        · simp only [Rec.src, recOf, n3]; rw [List.append_assoc _ _ r2, ← d1, n1]; simp
        · simp only [recs, show splitTok (STR :: ts) = some ([STR], ts) by simp [splitTok, STR], Option.bind_some, ite_true, hn, d0]; exact e
      · cases h
    · split at h
      · rename_i hk; subst hk
        split at h
        · cases h
        split at h
        · rename_i w r1
          simp only [Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨l, r2, hp, h⟩ := h
          split at h
          · cases h
          rename_i bad; simp only [not_or, not_and, Decidable.not_not, ne_eq] at bad
          have hw : w = WHE ∨ w = 116 ∨ w = 118 := by
            rcases Classical.em (w = WHE) with a | a
            · exact .inl a
            · rcases Classical.em (w = 116) with b | b
              · exact .inr (.inl b)
              · exact .inr (.inr (bad.1 a b))
          obtain ⟨cs, c0, rfl, c1, c2, c3, c4⟩ := ctrF_src R G _ hp
          obtain ⟨o', T, rfl⟩ := Option.map_eq_some_iff.1 h
          have hm : (lowC cs).map (·.1) = cs.map (·.1) := by simp [lowC]
          rw [hm] at T ⊢
          have hs : (if (lowC cs).all (·.2.isEmpty) = true then mkE n (cs.map (·.1)) (w != WHE) else mkM ss n (lowC cs)) = ctrT ss n cs w := rfl
          rw [hs] at T ⊢
          have hn' : (ctrT ss n cs w).name = n := by unfold ctrT; split <;> rfl
          have hq : (recI rs ss n cs w).isOption = false := by unfold recI Rec.isOption; dsimp only; split <;> first | rfl | (rename_i e; split at e <;> first | cases e | (split at e <;> cases e))
          refine add (q := recI rs ss n cs w) (n3.trans hn'.symm) hn' rfl hq (by unfold ctrT; split <;> rfl) (recI_reads c4) (.inr rfl) ?_ (.kw w (by rcases hw with rfl | rfl | rfl <;> decide) c3) T fun g x e => ?_
          · rw [recI_src n3 c2 hw, List.append_assoc _ _ r2, ← c1, n1]; simp
          · simp only [recs, show splitTok (IND :: ts) = some ([IND], ts) by simp [splitTok, IND], Option.bind_some, show ([IND] : W) ≠ [STR] by decide, ite_false, ite_true, hn, c0]; exact e
        · cases h
      split at h
      rotate_left
      · cases h
      rename_i hk; subst hk
      -- a def: its header `a`, its body, the rest `r'`
      have go : ∀ {a a' b b' r' o' : W} {ds' : List D}, r = a ++ b ++ r' → Header rs a a' → (b.head? = b'.head? ∧ (b.head? = some 9 ∨ b.head? = some 18)) → Eat r r' →
          top f ss ds' r' = some o' → o = [1] ++ n ++ a' ++ b' ++ o' →
          ∃ new, (∀ g, (1 :: ts).length < g → recs g rs ss (1 :: ts) = some (rs ++ new)) ∧ Lowered rs (1 :: ts) o (rs ++ new) ∧
            (∀ g, (1 :: ts).length < g → declared g (1 :: ts) = (new.filter (!·.isOption)).map fun r => wd r.name) ∧ ∀ r ∈ rs ++ new, Reads r.words r.stands := by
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
theorem ds_eq (ws : W) : DsSpec.ds ws = ((beforeTypes ws).bind tyDs).bind BytSpec.byts := by
  simp only [DsSpec.ds, beforeTypes, Option.bind_assoc, Option.map_eq_bind, Function.comp_def, Option.bind_some]

/-- **every program nano's front end accepts has its type records, and they describe it**.  PROVED FROM THE WORDS THE TYPES STAGE READS
(`beforeTypes`): that the lexer and the earlier stages leave the declarations of the text alone is tested (typerec.py, leanrec.py), not proved -/
theorem typeRecs_ok {src : List UInt8} {o : List (String × ExprSpec.X × ExprSpec.X)} (h : ExprSpec.emitXs src = .ok o) :
    ∃ rs, typeRecs src = some rs ∧ Describes rs src := by
  unfold ExprSpec.emitXs at h
  rcases h1 : ExprSpec.lexN src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : DsSpec.ds ws with _ | lo' <;> rw [h2] at h <;> simp only at h
  · cases h
  clear h
  rw [ds_eq] at h2
  obtain ⟨lo, h3, h6⟩ := Option.bind_eq_some_iff.1 h2
  replace h2 : DsSpec.ds ws = BytSpec.byts lo := by rw [ds_eq, h3, Option.bind_some]
  clear h6
  obtain ⟨ts, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  unfold tyDs at h5
  split at h5
  · rename_i n; cases h5
    have E := noTy_eat _ _ n
    have np : DotSpec.OPT.isPrefixOf lo = false := by
      cases e : DotSpec.OPT.isPrefixOf lo with
      | false => rfl
      | true => obtain ⟨x, rfl⟩ := List.isPrefixOf_iff_prefix.1 e; rw [noTy.eq_def] at n; simp [DotSpec.OPT, splitTok] at n
    refine ⟨[], ?_, ⟨ws, [], lo, lo, h1, h4, h2, .inl rfl, declared_eat E (fun g hg => ?_) _ (by omega), .inl ⟨rfl, rfl⟩⟩, by simp, by simp⟩
    · simp only [typeRecs, h1, h4, Option.bind_some, np, ite_false, Bool.false_eq_true]
      refine recs_eat E (fun g hg => ?_) _ (by omega)
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
      simp [recs]
    · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
      simp [declared, splitTok]
  · obtain ⟨o', h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h7
    have out : ∀ {p r d : W} {rs : List Rec} {l : W}, ts = p ++ r → (p = [] ∨ p = DotSpec.OPT) → o' = d ++ l → Idents (if p = [] then [] else [recO .u64 [3] .uw]) d →
        Lowered (if p = [] then [] else [recO .u64 [3] .uw]) r l rs → (∀ q ∈ rs, Reads q.words q.stands) →
        declared (r.length + 1) r = ((rs.filter (!·.isOption)).map fun r => wd r.name) → (∀ q ∈ rs, q.encoding = .undefined) → Describes rs src := by
      intro p r d rs l e1 e2 e3 g1 g2 g3 g4 g5
      subst e1 e3
      refine ⟨⟨ws, p, r, lo, h1, h4, h2, e2, g4, .inr ⟨l, _, d, g2, g1, ⟨!occurs UID ((p ++ r).length + 1) (p ++ r) && occurs UID ((d ++ l).length + 1) (d ++ l), !occurs NID ((p ++ r).length + 1) (p ++ r) && occurs NID ((d ++ l).length + 1) (d ++ l), !occurs AscSpec.IDB ((p ++ r).length + 1) (p ++ r) && occurs AscSpec.IDB ((d ++ l).length + 1) (d ++ l), occurs BID ((d ++ l).length + 1) (d ++ l),
        occurs LID ((d ++ l).length + 1) (d ++ l), rfl⟩, ?_⟩⟩, g3, g5⟩
      rw [← h7.2]; cases occurs UID ((p ++ r).length + 1) (p ++ r) <;> cases occurs UID ((d ++ l).length + 1) (d ++ l) <;> cases occurs NID ((p ++ r).length + 1) (p ++ r) <;> cases occurs NID ((d ++ l).length + 1) (d ++ l) <;>
        cases occurs AscSpec.IDB ((p ++ r).length + 1) (p ++ r) <;> cases occurs AscSpec.IDB ((d ++ l).length + 1) (d ++ l) <;> simp
    by_cases p : DotSpec.OPT.isPrefixOf ts = true
    · obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 p
      subst e
      simp only [p, ite_true, List.drop_left] at h6
      obtain ⟨o1, h6, e⟩ := Option.map_eq_some_iff.1 h6
      have R0 : Rel [recO .u64 [3] .uw] [mkO [] 1] := ⟨rfl, rfl, rfl, fun q hq _ => by simp at hq; subst hq; rfl, fun k q hq _ => by simp at hq⟩
      obtain ⟨new, g1, g2, g3, g4⟩ := top_recs _ R0 (by intro q hq; rw [List.mem_singleton.1 hq]; exact recO_reads reads_u) h6
      refine ⟨_, ?_, out (p := DotSpec.OPT) rfl (.inr rfl) e.symm ?_ g2 g4 ?_ ?_⟩
      · simp only [typeRecs, h1, h4, Option.bind_some, p, ite_true, List.drop_left]; exact g1 _ (by omega)
      · rw [ite_eq_right (by decide)]; simp only [reduceCtorEq, ite_false]; unfold tdef; split
        · exact ⟨[recO .u64 [3] .uw], .refl _, rfl⟩
        · exact ⟨[], by simp, by simp⟩
      · rw [g3 _ (by omega)]; rfl
      · intro q _; cases q.encoding; rfl
    · simp only [p, ite_false, Bool.false_eq_true] at h6
      obtain ⟨o1, h6, e⟩ := Option.map_eq_some_iff.1 h6
      obtain ⟨rs, g1, g2, g3, g4⟩ := top_recs (rs := []) _ ⟨rfl, rfl, rfl, by simp, by simp⟩ (by simp) h6
      refine ⟨_, ?_, out (p := []) rfl (.inl rfl) e.symm ⟨[], by simp, by simp⟩ g2 g4 ?_ ?_⟩
      · simp only [typeRecs, h1, h4, Option.bind_some, p, ite_false, Bool.false_eq_true]; exact g1 _ (by omega)
      · rw [g3 _ (by omega)]; rfl
      · intro q _; cases q.encoding; rfl

/-! ## a program's input and output -/
open ExprSpec in
theorem emitAll_last {ds : List DefI} : ∀ {as : List DefA} {i : Nat} {st : Sd} {o : List (String × X × X)}, emitAll ds i as st = some o → as ≠ [] →
    ∃ di v, ds[i + (as.length - 1)]? = some di ∧ o.getLast? = some (nameS di.name, piX (mv di.cj di.params) (shTy di.res), v)
  | [], _, _, _, _, ne => absurd rfl ne
  | da :: as, i, st, o, h, _ => by
    simp only [emitAll] at h
    split at h
    · cases h
    simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨b, st1, st2, -, di, hd, t, v, he, rest, hr, h⟩ := h
    injection h with h; subst h
    by_cases e : as = []
    · subst e
      have hr' : rest = [] := by rw [emitAll.eq_def] at hr; split at hr <;> simp_all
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
    · obtain ⟨di', v', g1, g2⟩ := emitAll_last hr e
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
      obtain ⟨_, ⟨nw, e1, e2⟩, -⟩ := pDefs_shape _ _ _ _ _ _ (by simp) hp
      rw [e1]; simpa using e2
    simp [List.eq_nil_of_length_eq_zero this] at hd
  obtain ⟨di, v, g1, g2⟩ := emitAll_last e ne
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
