/- Nano/Main/Sem: the machine-independent half of the end-to-end statement:
the lexer facts (`lexes_len`). The driver `mC`, the stage hypotheses `ParStage`/`LinearK`
and the driver facts are in Nano/Main/SemDefs.lean (imported here); the meaning `Sem` of a resolved program and `κC` are
in Nano/Main/SemCore.lean.  No machine model here; the front-end
theorem `compiler_correctG` is in Nano/Main/Compile.lean, the machine side in Nano/Main/TopOn.lean.-/
import Nano.Lexer.Lex2Sound
import Nano.Lexer.Lay
import Nano.Parser.Par1
import Nano.Lexer.Typ
import Nano.Codegen.Gen
import Nano.Ownership.Own
import Nano.Ownership.OwnSpec
import Nano.Parser.ParInv
import Nano.Lexer.MainTokWF
import Nano.Parser.ParSerLen
import Nano.Parser.NumC
import Nano.Main.SemCore
import Nano.Main.SemDefs

namespace NanoMain
open ParSpec

/-! ## lexer facts used by the composition (the driver `mC`, the stage hypotheses and the driver facts are in
Nano/Main/SemDefs.lean) -/

theorem op_ne : ∀ e ∈ LexSpec.opTable, e.1.length ≥ 1 := by decide

theorem isD_isW (c : UInt8) (h : LexSpec.isD c = true) : LexSpec.isW c = true := by
  have : ∀ n : Fin 256, LexSpec.isD (UInt8.ofFin n) = true → LexSpec.isW (UInt8.ofFin n) = true := by decide +kernel
  exact this c.toFin h

theorem sum2 (L : List UInt8) : (L.map (fun _ => (2 : Nat))).sum = 2 * L.length := by
  induction L <;> simp_all; omega

theorem docWs_len : ∀ (f : Nat) (l t : List UInt8), LexSpec.docWs f l = some t → t.length ≤ l.length
  | 0, _, _, h => by simp [LexSpec.docWs] at h
  | _ + 1, [], t, h => by simp [LexSpec.docWs] at h; subst h; simp
  | f + 1, c :: r, t, h => by
    simp only [LexSpec.docWs] at h
    split at h
    · have := docWs_len f r t h; simp; omega
    split at h
    · cases h
    split at h
    · have := docWs_len f _ t h; have := (List.dropWhile_suffix (· != 10) (l := r)).length_le; simp; omega
    split at h
    · obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.1 h
      have := docWs_len f u t hd; have := LexSpec.blockEnd_le 0 _ _ hu
      have : r.tail.tail.length ≤ r.length := by simp only [List.length_tail]; omega
      simp; omega
    · cases h; simp

theorem attrEnd_len : ∀ (l w : List UInt8) (d : Bool) (t : List UInt8), LexSpec.attrEnd l w d = some t → t.length < l.length
  | [], _, _, _, h => by simp [LexSpec.attrEnd] at h
  | b :: r, w, d, t, h => by
    simp only [LexSpec.attrEnd] at h
    split at h
    · split at h
      · cases h
      · have := attrEnd_len r _ _ t h; simp; omega
    · split at h
      · cases h
      · split at h
        · have := attrEnd_len r _ _ t h; simp; omega
        · split at h
          · split at h
            · have := attrEnd_len r _ _ t h; simp; omega
            · cases h
          · split at h
            · split at h
              · cases h; simp
              · cases h
            · cases h

theorem dw_len {p : UInt8 → Bool} (l : List UInt8) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_suffix p).length_le

theorem scopeLine_len (k : Nat) (r n e : List UInt8) (h : LexSpec.scopeLine k r = some (n, e)) :
    n.length + e.length ≤ r.length := by
  unfold LexSpec.scopeLine at h
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  · have h1 := List.takeWhile_append_dropWhile (p := LexSpec.isW) (l := r.dropWhile (· == 32))
    have h2 := congrArg List.length h1; simp only [List.length_append] at h2
    have := dw_len (p := (· == 32)) r
    have := dw_len (p := (· == 32)) ((r.dropWhile (· == 32)).dropWhile LexSpec.isW)
    omega

theorem chr_len {q : UInt8} {l r : List UInt8} {b : UInt8} (h : LexSpec.chr q l = some (b, r)) : r.length < l.length := by
  unfold LexSpec.chr at h
  split at h
  · split at h
    · injection h with h; injection h with _ h; subst h; simp; omega
    · cases h
  · repeat' (split at h)
    all_goals first | (cases h; done) | (injection h with h; injection h with _ h; subst h; simp; omega)
  · split at h
    · injection h with h; injection h with _ h; subst h; simp
    · cases h
  · cases h
/-- a text of n bytes is 2 n + 1 words -/
theorem text_len : ∀ (f : Nat) (l : List UInt8) (w : List UInt64) (r : List UInt8), LexSpec.text f l = some (w, r) → w.length + 2 * r.length ≤ 2 * l.length ∧ r.length < l.length
  | 0, _, _, _, h => by simp [LexSpec.text] at h
  | f + 1, l, w, r, h => by
    unfold LexSpec.text at h
    by_cases i1 : l.head? = some 34
    · rw [ite_eq_left i1] at h; cases h; cases l <;> simp at i1 ⊢; omega
    rw [ite_eq_right i1] at h
    obtain ⟨⟨b, r1⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
    have := chr_len hc
    simp only at h
    by_cases i2 : b = 0
    · rw [ite_eq_left i2] at h; cases h
    rw [ite_eq_right i2] at h
    obtain ⟨⟨w1, r2⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    cases he; have := text_len f _ _ _ h1; simp; omega
/-- a character constant is 13 words and at least 9 bytes -/
theorem charNum_len (l : List UInt8) (e : List UInt64) (r : List UInt8) (h : LexSpec.charNum l = some (e, r)) : e.length = 13 ∧ r.length + 7 ≤ l.length := by
  unfold LexSpec.charNum at h
  obtain ⟨⟨b, r1⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
  have hl := chr_len hc
  simp only at h
  generalize hs' : (if LexSpec.TONAT.isPrefixOf r1.tail = true then LexSpec.TONAT else LexSpec.TOU64) = s at h
  have hs6 : 6 ≤ s.length := by rw [← hs']; split <;> decide
  split at h
  · rename_i hs
    have hp := (List.isPrefixOf_iff_prefix.1 hs.2.1).length_le
    injection h with h; injection h with h1 h2; subst h1 h2
    refine ⟨rfl, ?_⟩
    have : r1.tail.length = r1.length - 1 := by simp
    simp only [List.length_drop]; omega
  · cases h

/-- a step writes at most 9 words per byte it reads, and it reads one -/
theorem step_len' (l : List UInt8) (e : List UInt64) (r : List UInt8) (h : LexSpec.step l = some (e, r)) :
    (e.length + 9 * r.length ≤ 9 * l.length) ∧ (r.length < l.length) := by
  match l, h with
  | c :: rr, h =>
    simp only [LexSpec.step] at h
    have htl : rr.tail.length ≤ rr.length := by cases rr <;> simp
    -- `by_cases` + `rw`, not `split at h`: the merged `step` makes `split`'s internal simp exceed its step bound
    by_cases i1 : ((c == 32 && rr.head? != some 46) || c == 10 || (c == 13 && rr.head? == some 10)) = true
    · rw [ite_eq_left i1] at h; cases h; simp; omega
    rw [ite_eq_right i1] at h
    by_cases i2 : (c == 45 && rr.head? == some 45) = true
    · rw [ite_eq_left i2] at h; cases h; have := dw_len (p := (· != 10)) rr.tail; simp; omega
    rw [ite_eq_right i2] at h
    by_cases i3 : (c == 45 && rr.head? == some 62) = true
    · rw [ite_eq_left i3] at h; cases h; simp; omega
    rw [ite_eq_right i3] at h
    split at h
    · obtain ⟨t, hb, he⟩ := Option.bind_eq_some_iff.1 h
      have he' : e = [] ∧ r = t := by split at he <;> simp_all
      obtain ⟨rfl, rfl⟩ := he'
      have htt : rr.tail.tail.length ≤ rr.tail.length := by cases rr.tail <;> simp
      split at hb
      · obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.1 hb
        have := docWs_len _ _ _ hu; have := LexSpec.blockEnd_le 0 _ _ hd; simp; omega
      · have := LexSpec.blockEnd_le 0 _ _ hb; simp; omega
    split at h
    · obtain ⟨t, hb, he⟩ := Option.bind_eq_some_iff.1 h
      have he' : e = [] ∧ r = t := by split at he <;> simp_all
      obtain ⟨rfl, rfl⟩ := he'
      have := attrEnd_len _ _ _ _ hb; simp; omega
    split at h
    · obtain ⟨⟨w, t⟩, hw, he⟩ := Option.map_eq_some_iff.1 h
      cases he; have := text_len _ _ _ _ hw; simp; omega
    split at h
    · have := charNum_len _ _ _ h; simp; omega
    split at h
    · rename_i s k hf
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have h1 := op_ne _ hm
      simp at h1 ⊢; omega
    · have hw : ((c :: rr).takeWhile LexSpec.isW).length + ((c :: rr).dropWhile LexSpec.isW).length = rr.length + 1 := by
        have := List.takeWhile_append_dropWhile (p := LexSpec.isW) (l := c :: rr)
        have := congrArg List.length this; simp only [List.length_append] at this; simpa using this
      have hc : ∀ hc : LexSpec.isW c = true, ((c :: rr).takeWhile LexSpec.isW).length ≥ 1 := by
        intro hc; simp [hc]
      split at h
      · rename_i hd
        split at h
        · cases h; have := hc (isD_isW c hd); simp [LexSpec.le8]; omega
        · split at h
          · cases h; have := hc (isD_isW c hd); simp [LexSpec.le8]; omega
          · cases h
      · split at h
        · have := hc ‹_›
          split at h
          · cases h
          split at h
          · obtain ⟨⟨n, e'⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
            cases he
            have := scopeLine_len _ _ _ _ hs
            have : ∀ o, (LexSpec.scopeTok o n).length ≤ 2 * n.length + 3 := fun o => by
              unfold LexSpec.scopeTok; split <;> simp [List.length_flatMap, sum2] <;> omega
            refine ⟨Nat.le_trans (Nat.add_le_add_right (this _) _) ?_, ?_⟩ <;> simp only [List.length_cons] <;> omega
          split at h
          · split at h
            · cases h; simp; omega
            · cases h
          split at h
          · cases h
          cases h
          split
          · simp; omega
          · simp only [List.length_cons, List.length_append, List.length_flatMap, List.length_nil]
            simp [sum2]; omega
        · cases h

theorem step_len (l : List UInt8) (e : List UInt64) (r : List UInt8) (h : LexSpec.step l = some (e, r)) : e.length + 9 * r.length ≤ 9 * l.length :=
  (step_len' l e r h).1

/-- the lexer's output is at most 9 words per input byte -/
theorem lexes_len {x : List UInt8} {ts : List UInt64} (h : LexSpec.Lexes x ts) : ts.length ≤ 9 * x.length := by
  induction h with
  | nil => simp
  | cons hs _ ih => have := step_len _ _ _ hs; simp only [List.length_append]; omega

end NanoMain
