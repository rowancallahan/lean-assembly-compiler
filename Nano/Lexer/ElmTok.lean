/- Nano/Lexer/ElmTok: the pass for `UInt8` elements gives whole tokens (`elms_tokWF`). -/
import Nano.Lexer.BldTok
import Nano.Lexer.ElmSound
-- Lean 4.37 would decide `∀ c ∈ list` over all 2^64 numbers (`UInt64.instDecidableForall`): the list's elements first
attribute [local instance 2000] List.decidableBAll
namespace BldSpec
open DsSpec FunSpec CtrSpec NanoMain LstSpec ParSpec

theorem tok_some {ts : W} (h : TokLG ts) (hn : splitTok ts = none) : ts = [] := by
  cases h with
  | nil => rfl
  | id nm h1 hb _ => simp [splitTok, identTok_flat] at hn
  | num bs h8 _ _ => simp [splitTok] at hn; omega
  | kw t h5 hf => simp [splitTok, h5, hf] at hn
  | pp t hk => rcases hk with rfl | rfl <;> simp [splitTok] at hn
  | op t ho => cases ho
  | cn t _ hk => rcases hk with rfl | rfl <;> simp [splitTok] at hn
  | cm t l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp [splitTok, n5, n14] at hn
  | fn t _ l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp [splitTok, n5, n14] at hn

theorem elm_tok : ∀ (f : Nat) (l o s : Bool) (ts : W), ts.length < f → TokLG ts → FragG (elm f l o s ts).1 ∧ Suf ts (elm f l o s ts).2 ∧
    ((elm f l o s ts).2 = [] ∨ (elm f l o s ts).2.head? = some 7 ∨ (elm f l o s ts).2.head? = some 31)
  | 0, _, _, _, _, h, _ => by omega
  | f + 1, l, o, s, ts, hf, ht => by
    simp only [elm]
    rcases sp : splitTok ts with _ | ⟨a, r⟩
    · exact ⟨fg_nil, .refl _, .inl (tok_some ht sp)⟩
    have h := PrjSpec.splitTok_len sp
    have h1 := DsSpec.splitTok_len sp
    obtain ⟨hr, ha⟩ := splitQ ht sp
    have s1 : Suf ts r := .step sp (.refl _)
    dsimp only
    have hp : ∀ b : Bool, FragG (if b = true then [6] ++ C ++ [6, 6] ++ D ++ [6] else ([] : W)) := fun b => by
      cases b
      · exact fg_nil
      · have c : FragG C := fg_nm 99 (by decide)
        have d : FragG D := fg_nm 100 (by decide)
        rw [ite_eq_left rfl]; frag
    have he : ∀ b : Bool, FragG (if b = true then [7, 7, 7, 7] else ([] : W)) := fun b => by cases b <;> first | exact fg_nil | exact fg_kws _ (by decide)
    have hp := hp (s && genE l ts); have he := he o
    generalize (if (s && genE l ts) = true then [6] ++ C ++ [6, 6] ++ D ++ [6] else []) = p at *
    generalize (if o = true then [7, 7, 7, 7] else []) = e at *
    split
    · rename_i q
      refine ⟨he, .refl _, .inr ?_⟩
      have := splitTok_app sp
      rcases q with rfl | rfl <;> rw [this]
      · exact .inl rfl
      · exact .inr rfl
    split
    · obtain ⟨i1, i2, i3⟩ := elm_tok f (a == [30]) false true r (by omega) hr
      have il := elm_len f (a == [30]) false true r
      generalize elm f (a == [30]) false true r = q at *
      have k : FragG (q.2.take 1) ∧ Suf r q.2.tail := by
        rcases i3 with z | z | z
        · rw [z]; rw [z] at i2; exact ⟨fg_nil, i2⟩
        · refine ⟨?_, i2.trans (Suf.one z (by decide) (by decide))⟩
          rw [show q.2.take 1 = [7] by cases h : q.2 with | nil => rw [h] at z; cases z | cons x y => rw [h] at z; cases z; rfl]; exact fg_kws _ (by decide)
        · refine ⟨?_, i2.trans (Suf.one z (by decide) (by decide))⟩
          rw [show q.2.take 1 = [31] by cases h : q.2 with | nil => rw [h] at z; cases z | cons x y => rw [h] at z; cases z; rfl]; exact fg_kws _ (by decide)
      have ql : q.2.tail.length ≤ r.length := by obtain ⟨-, w, hw, -⟩ := k.2.tok hr; rw [hw, List.length_append]; omega
      obtain ⟨j1, j2, j3⟩ := elm_tok f l (o || (s && genE l ts)) false q.2.tail (by omega) (k.2.tok hr).1
      exact ⟨fg_app (fg_app (fg_app (fg_app hp ha) i1) k.1) j1, (s1.trans k.2).trans j2, j3⟩
    split
    · obtain ⟨i1, i2, i3⟩ := elm_tok f l false true r (by omega) hr
      exact ⟨fg_app (fg_app he ha) i1, s1.trans i2, i3⟩
    · obtain ⟨i1, i2, i3⟩ := elm_tok f l (o || (s && genE l ts)) ([[9], [13], [19], [33], [34], [87]].contains a) r (by omega) hr
      exact ⟨fg_app (fg_app hp ha) i1, s1.trans i2, i3⟩

theorem elms_tokWF {ts o : W} (ht : TokLG ts) (h : elms ts = some o) : TokLG o := by
  unfold elms at h; split at h
  · cases h; exact ht
  · dsimp only at h; split at h
    · cases h; exact frag_tok (elm_tok _ _ _ _ _ (by omega) ht).1
    · cases h
end BldSpec
