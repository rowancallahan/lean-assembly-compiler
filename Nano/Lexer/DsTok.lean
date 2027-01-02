/- Nano/Lexer/DsTok: the desugared words are a well-formed token buffer (`TokTW`, the parser's hypothesis),
and a token buffer without the identifier `match` desugars to itself. -/
import Nano.Lexer.WildSound
import Nano.Lexer.SmlId
import Nano.Lexer.CmpSound
import Nano.Lexer.HoleSound
import Nano.Lexer.ValTok
import Nano.Lexer.MainTokWF
-- Lean 4.37 would decide `∀ c ∈ list` over all 2^64 numbers (`UInt64.instDecidableForall`): the list's elements first
attribute [local instance 2000] List.decidableBAll
namespace DsSpec
open ParSpec NanoMain

/-- a piece of words that is a sequence of whole tokens -/
def Frag (a : List UInt64) : Prop := ∀ r toks, TokT r toks → ∃ toks', TokT (a ++ r) toks'

theorem frag_nil : Frag [] := fun _ toks h => ⟨toks, h⟩
theorem frag_app {a b : List UInt64} (ha : Frag a) (hb : Frag b) : Frag (a ++ b) := fun r toks h => by
  obtain ⟨t1, h1⟩ := hb r toks h
  obtain ⟨t2, h2⟩ := ha _ t1 h1
  exact ⟨t2, by simpa [List.append_assoc] using h2⟩
theorem frag_kw (k : UInt64) (h5 : k ≠ 5) (h14 : k ≠ 14) (hok : dsTag k.toNat = true) : Frag [k] :=
  fun _ _ h => ⟨_, TokT.kw k h5 h14 hok h⟩
theorem frag_MU : Frag MU := fun r toks h => by
  have := TokT.id [36] (by simp) (by decide) h
  exact ⟨_, by simpa [MU] using this⟩

theorem frag_kws : ∀ (l : List UInt64), (∀ k ∈ l, k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true) → Frag l
  | [], _ => frag_nil
  | k :: l, h => by
    have := frag_app (frag_kw k (h k (by simp)).1 (h k (by simp)).2.1 (h k (by simp)).2.2)
      (frag_kws l (fun k' hk => h k' (by simp [hk])))
    simpa using this

/-- the first token of a well-formed buffer is a whole token, and the rest is well formed -/
theorem split_frag {ts : List UInt64} {toks : List Tok} (ht : TokT ts toks) {a r : List UInt64}
    (h : splitTok ts = some (a, r)) : Frag a ∧ ∃ toks', TokT r toks' := by
  have e := splitTok_app h
  cases ht with
  | nil => simp [splitTok] at h
  | @kw r0 toks0 k h5 h14 hok h0 =>
    simp only [splitTok, h5, h14, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨frag_kw k h5 h14 hok, _, h0⟩
  | @num r0 toks0 bs h8 hb h0 =>
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e1 : (bs ++ r0).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r0).drop 8 = r0 := List.drop_left' h8
    rw [e1, e2]
    exact ⟨fun r toks hr => ⟨_, by simpa using TokT.num bs h8 hb hr⟩, _, h0⟩
  | @id r0 toks0 nm hne hnb h0 =>
    have hi : ∀ (m : List UInt64) (r' : List UInt64), identTok (m.flatMap (fun c => [1, c]) ++ 0 :: r') =
        some (m.flatMap (fun c => [1, c]) ++ [0], r') := by
      intro m r'; induction m with
      | nil => simp [identTok]
      | cons c m ih => simp [identTok, ih]
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, hi,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun r toks hr => ⟨_, by simpa using TokT.id nm hne hnb hr⟩, _, h0⟩

end DsSpec

namespace DsSpec
open ParSpec NanoMain

theorem tokL_tail {k : UInt64} {r : List UInt64} {toks : List Tok} (h : TokT (k :: r) toks) (h5 : k ≠ 5) (h14 : k ≠ 14) :
    ∃ toks', TokT r toks' := by
  cases h with
  | kw _ _ _ _ h0 => exact ⟨_, h0⟩
  | num => exact absurd rfl h5
  | id => exact absurd rfl h14

theorem kws_ok : ∀ k ∈ ([1, 2, 6, 7, 9, 13, 15, 18, 19, 22, 23, 27, 32, 33, 34] : List UInt64), k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true := by
  decide

theorem fk (l : List UInt64) (h : ∀ k ∈ l, k ∈ ([1, 2, 6, 7, 9, 13, 15, 18, 19, 22, 23, 27, 32, 33, 34] : List UInt64)) : Frag l :=
  frag_kws l (fun k hk => kws_ok k (h k hk))

theorem fpre (b : Bool) : Frag (if b then [] else [34]) := by
  split
  · exact frag_nil
  · exact fk _ (by decide)

/-- the literals of an or-pattern are whole tokens, and so is their value `orCode` -/
theorem lits_frag : ∀ (f : Nat) (ts : List UInt64) (ws : List (List UInt64)) (r2 : List UInt64) (toks : List Tok),
    TokT ts toks → lits f ts = some (ws, r2) → Frag (orCode ws) ∧ ws ≠ [] ∧ ∃ toks', TokT r2 toks'
  | 0, _, _, _, _, _, h => by simp [lits] at h
  | f + 1, ts, ws, r2, toks, ht, h => by
    simp only [lits] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    by_cases c5 : a.head? = some 5
    · rw [ite_eq_left c5] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simpa [orCode] using fa, by simp, tokL_tail hr (by decide) (by decide)⟩
      · obtain ⟨⟨ws', r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨tr', hr'⟩ := tokL_tail hr (by decide) (by decide)
        obtain ⟨g1, g2, g3⟩ := lits_frag f _ _ _ _ hr' hl
        refine ⟨?_, by simp, g3⟩
        cases ws' with
        | nil => exact absurd rfl g2
        | cons w2 ws' =>
          have := frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (fk [32] (by decide)) fa)
            (fk [23] (by decide))) frag_MU) (fk [33] (by decide))) frag_MU) (frag_app (fk [34] (by decide)) g1)
          simpa [orCode] using this
      · cases h
    · rw [ite_eq_right c5] at h; cases h

theorem frag_MU2 : Frag MU2 := fun r toks h => by
  have := TokT.id [36, 36] (by simp) (by decide) h
  exact ⟨_, by simpa [MU2] using this⟩

theorem frag_ZERO : Frag ZERO := fun r toks h => by
  have := TokT.num [0, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) h
  exact ⟨_, by simpa [ZERO] using this⟩
theorem frag_ONE : Frag ONE := fun r toks h => by
  have := TokT.num [1, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) h
  exact ⟨_, by simpa [ONE] using this⟩

theorem pat1_frag {l r : List UInt64} {p : Option (List UInt64)} {toks : List Tok} (ht : TokT l toks)
    (h : pat1 l = some (p, r)) : (∀ a, p = some a → Frag a) ∧ ∃ toks', TokT r toks' := by
  unfold pat1 at h
  obtain ⟨⟨a, r'⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  obtain ⟨fa, tr, hr⟩ := split_frag ht hs
  by_cases c5 : a.head? = some 5
  · rw [ite_eq_left c5] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => (by cases hx; exact fa), tr, hr⟩
  · rw [ite_eq_right c5] at h
    by_cases cw : a = WILD
    · rw [ite_eq_left cw] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun x hx => (by cases hx), tr, hr⟩
    · rw [ite_eq_right cw] at h; cases h

/-- the code of a two-scrutinee arm is whole tokens -/
theorem pat2_frag {r1 r2 : List UInt64} {p q : Option (List UInt64)} {toks : List Tok} (b : Bool) (ht : TokT r1 toks)
    (h : pat2 r1 = some (p, q, r2)) : Frag (armCode2 b p q).1 ∧ ∃ toks', TokT r2 toks' := by
  unfold pat2 at h
  obtain ⟨⟨p', ra⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h
  obtain ⟨fp, ta, hra⟩ := pat1_frag ht h1
  split at h
  · obtain ⟨tb, hrb⟩ := tokL_tail hra (by decide) (by decide)
    obtain ⟨⟨q', rc⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fq, tc, hrc⟩ := pat1_frag hrb h2
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, tokL_tail hrc (by decide) (by decide)⟩
      rcases p' with _ | x <;> rcases q' with _ | y
      · exact fpre b
      · exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32] (by decide))) (fq y rfl)) (fk [23] (by decide)))
          frag_MU2) (fk [33] (by decide))
      · exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32] (by decide))) (fp x rfl)) (fk [23] (by decide)))
          frag_MU) (fk [33] (by decide))
      · exact frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app
          (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32, 6, 32] (by decide))) (fp x rfl))
          (fk [23] (by decide))) frag_MU) (fk [33, 6, 32] (by decide))) (fq y rfl)) (fk [23] (by decide))) frag_MU2)
          (fk [33] (by decide))) frag_ONE) (fk [34] (by decide))) frag_ZERO) (fk [7, 34] (by decide))) frag_ZERO)
          (fk [7, 23] (by decide))) frag_ONE) (fk [33] (by decide))
    · cases h
  · cases h

theorem pat_frag {r1 r2 w : List UInt64} {p : Pat} {b c : Bool} {toks : List Tok} (ht : TokT r1 toks)
    (hp : pat r1 = some (p, r2)) (ha : armCode b p = some (w, c)) : Frag w ∧ ∃ toks', TokT r2 toks' := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  obtain ⟨fa, tr, hr⟩ := split_frag ht hs
  have one : ∀ (r' : List UInt64), r = 19 :: r' → ∃ toks', TokT r' toks' := by
    intro r' e; subst e; exact tokL_tail hr (by decide) (by decide)
  by_cases c5 : a.head? = some 5
  · rw [ite_eq_left c5] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      refine ⟨?_, one _ rfl⟩
      exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32] (by decide))) fa) (fk [23] (by decide))) frag_MU)
        (fk [33] (by decide))
    · obtain ⟨⟨ws, r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 hp
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨g1, -, g3⟩ := lits_frag _ _ _ _ _ ht hl
      refine ⟨?_, g3⟩
      exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32, 6] (by decide))) g1) (fk [7, 23] (by decide)))
        frag_MU) (fk [33] (by decide))
  rw [ite_eq_right c5] at hp
  by_cases cw : a = WILD
  · rw [ite_eq_left cw] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      exact ⟨fpre b, one _ rfl⟩
    · cases hp
  rw [ite_eq_right cw] at hp
  by_cases c14 : a.head? = some 14
  · rw [ite_eq_left c14] at hp
    split at hp
    · split at hp
      · split at hp <;>
        · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp
          simp only [Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [armCode] at ha
      · cases hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode] at ha
      split at ha
      · cases ha
      simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      refine ⟨?_, one _ rfl⟩
      exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [2] (by decide))) fa) (fk [9] (by decide))) frag_MU)
        (fk [13] (by decide))
    · cases hp
  rw [ite_eq_right c14] at hp
  by_cases c6 : a = [6]
  · rw [ite_eq_left c6] at hp
    obtain ⟨⟨x, r1'⟩, hx, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp
    obtain ⟨fx, tx, hrx⟩ := split_frag hr hx
    split at hp
    · split at hp
      · obtain ⟨t2, hr2⟩ := tokL_tail hrx (by decide) (by decide)
        obtain ⟨⟨y, r3⟩, hy, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp
        obtain ⟨fy, ty, hry⟩ := split_frag hr2 hy
        split at hp
        · split at hp
          · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
            obtain ⟨t3, hr3⟩ := tokL_tail hry (by decide) (by decide)
            obtain ⟨t4, hr4⟩ := tokL_tail hr3 (by decide) (by decide)
            cases b
            · simp [armCode] at ha
            · simp only [armCode, ite_true] at ha
              split at ha
              · cases ha
              simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
              refine ⟨?_, _, hr4⟩
              exact frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (fk [2, 6] (by decide)) fx)
                (fk [15] (by decide))) fy) (fk [7, 9] (by decide))) frag_MU) (fk [13] (by decide))
          · cases hp
        · cases hp
      · cases hp
    · cases hp
  · rw [ite_eq_right c6] at hp; cases hp

/-- the constructors of an arm are whole tokens -/
theorem ctrs_frag : ∀ (f : Nat) (ts ws r2 : List UInt64) (toks : List Tok), TokT ts toks → ctrs f ts = some (ws, r2) →
    Frag ws ∧ ∃ toks', TokT r2 toks'
  | 0, _, _, _, _, _, h => by simp [ctrs] at h
  | f + 1, ts, ws, r2, toks, ht, h => by
    simp only [ctrs] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨fa, tokL_tail hr (by decide) (by decide)⟩
      · obtain ⟨⟨ws', r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨tr', hr'⟩ := tokL_tail hr (by decide) (by decide)
        obtain ⟨g1, g2⟩ := ctrs_frag f _ _ _ _ hr' hl
        exact ⟨frag_app (frag_app fa (fk [18] (by decide))) g1, g2⟩
      · cases h
    · cases h

theorem patC_frag {r1 r2 ws : List UInt64} {toks : List Tok} (ht : TokT r1 toks) (hp : pat r1 = some (.ctr ws, r2)) :
    Frag ws ∧ ∃ toks', TokT r2 toks' := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  split at hp
  · split at hp
    · cases hp
    · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
  split at hp
  · split at hp <;> cases hp
  split at hp
  · split at hp
    · split at hp
      · split at hp
        · obtain ⟨_, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
        obtain ⟨⟨ws', r2'⟩, hl, he⟩ := Option.map_eq_some_iff.1 hp
        simp only [Prod.mk.injEq, Pat.ctr.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        exact ctrs_frag _ _ _ _ _ ht hl
      · cases hp
    · split at hp <;> cases hp
  split at hp
  · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp; split at hp
    · split at hp
      · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp; split at hp
        · split at hp <;> cases hp
        · cases hp
      · cases hp
    · cases hp
  · cases hp

/-! a constructor with the names of its fields -/
theorem identTok_flat (m r : List UInt64) :
    identTok (m.flatMap (fun c => [1, c]) ++ 0 :: r) = some (m.flatMap (fun c => [1, c]) ++ [0], r) := by
  induction m with
  | nil => simp [identTok]
  | cons c m ih => simp [identTok, ih]
theorem nmB_at {nm : List UInt64} (h : ∀ c ∈ nm, c.toNat < 256) (hd : 64 ∈ nm) : NmB nm :=
  ⟨h, fun hp => (show ∀ w ∈ preW.map (·.map UInt8.toUInt64), (64 : UInt64) ∉ w by decide) _ hp hd⟩
theorem splitT {ts a r : List UInt64} {toks : List Tok} (ht : TokT ts toks) (h : splitTok ts = some (a, r)) (h14 : a.head? = some 14) :
    ∃ nm : List UInt64, (∀ b ∈ nm, b.toNat < 256) ∧ a = 14 :: nm.flatMap (fun c => [1, c]) ++ [0] := by
  cases ht with
  | nil => simp [splitTok] at h
  | id nm hn hb _ =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨nm, hb.1, by simp⟩
  | num bs h8 _ _ =>
    simp only [List.cons_append, splitTok, ite_true] at h; split at h
    · cases h; simp at h14
    · cases h
  | kw t h5 hf => simp only [splitTok, h5, hf, ite_false] at h; cases h; simp at h14; exact absurd h14 hf
theorem cnames_frag : ∀ (f : Nat) (ts r2 : List UInt64) (ns : List (List UInt64)) (toks : List Tok), TokT ts toks → cnames f ts = some (ns, r2) →
    (∀ x ∈ ns, Frag x) ∧ ∃ toks', TokT r2 toks'
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, ts, r2, ns, toks, ht, h => by
    simp only [cnames] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    split at h
    · cases h; exact ⟨by simp, _, hr⟩
    split at h
    · obtain ⟨⟨l, r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      obtain ⟨g1, g2⟩ := cnames_frag f _ _ _ _ hr h1
      exact ⟨fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact fa; exact g1 x hx, g2⟩
    · cases h
theorem lastP_ok : ∀ nm : List UInt64, (∀ b ∈ nm, b.toNat < 256) → ∃ m : List UInt64, (∀ b ∈ m, b.toNat < 256) ∧ lastP (nm.flatMap (fun c => [1, c]) ++ [0]) = 14 :: m.flatMap (fun c => [1, c]) ++ [0]
  | [], _ => ⟨[], by simp, by simp [lastP]⟩
  | b :: nm, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, lastP]
    split
    · exact lastP_ok nm fun c hc => h c (by simp [hc])
    · exact ⟨b :: nm, h, by simp⟩
theorem clets_frag {m : List UInt64} (hm : ∀ b ∈ m, b.toNat < 256) : ∀ (ns : List (List UInt64)) (k : Nat), (∀ x ∈ ns, Frag x) → k + ns.length ≤ 10 →
    Frag (clets (14 :: m.flatMap (fun c => [1, c]) ++ [0]) k ns)
  | [], _, _, _ => frag_nil
  | x :: ns, k, h, hk => by
    simp only [List.length_cons] at hk
    refine frag_app ?_ (clets_frag hm ns (k + 1) (fun y hy => h y (by simp [hy])) (by omega))
    split
    · exact frag_nil
    · have hb : (48 + UInt64.ofNat k).toNat < 256 := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega
      have nm : Frag (MU.dropLast ++ [1, 46] ++ (DotSpec.fldN (14 :: m.flatMap (fun c => [1, c]) ++ [0]) k).tail) := fun r toks hr => by
        have B : ∀ b ∈ 36 :: 46 :: (m ++ [64, 48 + UInt64.ofNat k]), b.toNat < 256 := by
          intro b hb'; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl | h | rfl | rfl
          · decide
          · decide
          · exact hm b h
          · decide
          · exact hb
        have := TokT.id (36 :: 46 :: (m ++ [64, 48 + UInt64.ofNat k])) (by simp) (nmB_dot B (by simp)) hr
        have dl : (14 :: (m.flatMap (fun c => [1, c]) ++ [0])).dropLast = 14 :: m.flatMap (fun c => [1, c]) := by rw [← List.cons_append]; exact List.dropLast_concat
        exact ⟨_, by simpa [MU, DotSpec.fldN, dl] using this⟩
      have := frag_app (frag_app (frag_app (frag_app (fk [2] (by decide)) (h x (by simp))) (fk [9] (by decide))) nm) (fk [13] (by decide))
      simpa only [List.append_assoc] using this
theorem f8 (n : Nat) : Frag (List.replicate n 8) := frag_kws _ fun k hk => by rw [List.eq_of_mem_replicate hk]; decide
theorem patN_frag {r1 r2 c : List UInt64} {ns : List (List UInt64)} {toks : List Tok} (ht : TokT r1 toks) (hp : pat r1 = some (.con c ns, r2)) :
    Frag c ∧ (∃ nm : List UInt64, (∀ b ∈ nm, b.toNat < 256) ∧ c = 14 :: nm.flatMap (fun c => [1, c]) ++ [0]) ∧ (∀ x ∈ ns, Frag x) ∧ ∃ toks', TokT r2 toks' := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  split at hp
  · split at hp
    · cases hp
    · obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
  split at hp
  · split at hp <;> cases hp
  split at hp
  · rename_i h14
    split at hp
    · split at hp
      · split at hp
        · obtain ⟨⟨ns', r'⟩, h1, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
          obtain ⟨fa, tr, hr⟩ := split_frag ht hs
          obtain ⟨g1, g2⟩ := cnames_frag _ _ _ _ _ hr h1
          exact ⟨fa, splitT ht hs h14, g1, g2⟩
        · obtain ⟨_, -, hx⟩ := Option.map_eq_some_iff.1 hp; cases hx
      · cases hp
    · split at hp <;> cases hp
  split at hp
  · obtain ⟨⟨x, r1⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    simp only at hp; split at hp
    · split at hp
      · obtain ⟨⟨y, r3⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
        simp only at hp; split at hp
        · split at hp <;> cases hp
        · cases hp
      · cases hp
    · cases hp
  · cases hp

theorem f109 : Frag [109] := frag_kw 109 (by decide) (by decide) (by decide)
theorem f110 : Frag [110] := frag_kw 110 (by decide) (by decide) (by decide)

/-- the code of an arm of a match on an enum, or of the first arm of any match, is whole tokens -/
theorem armE_frag {r1 r2 w : List UInt64} {p : Pat} {b : Bool} {c : Nat} {toks : List Tok} (ht : TokT r1 toks)
    (hp : pat r1 = some (p, r2)) (ha : armE b p = some (w, c)) : Frag w ∧ ∃ toks', TokT r2 toks' := by
  have pre : Frag (if b then [] else [110, 34]) := by
    split
    · exact frag_nil
    · exact frag_app f110 (fk [34] (by decide))
  cases p with
  | ctr ws =>
    simp only [armE, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨g1, g2⟩ := patC_frag ht hp
    refine ⟨frag_app (frag_app ?_ g1) (fk [33] (by decide)), g2⟩
    split
    · exact f109
    · exact f110
  | con c ns =>
    simp only [armE] at ha
    split at ha
    · cases ha
    rename_i h9
    simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨g1, ⟨nm, k1, k2⟩, g3, g4⟩ := patN_frag ht hp
    obtain ⟨m, m1, m2⟩ := lastP_ok nm k1
    have e : lastP c.tail = 14 :: m.flatMap (fun c => [1, c]) ++ [0] := by rw [k2]; exact m2
    rw [e]
    refine ⟨frag_app (frag_app (frag_app (frag_app ?_ g1) (f8 _)) (fk [33] (by decide))) (clets_frag m1 ns 1 g3 (by omega)), g4⟩
    split
    · exact f109
    · exact f110
  | wild =>
    simp only [armE, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    exact ⟨pre, (pat_frag (b := true) ht hp rfl).2⟩
  | var y =>
    simp only [armE] at ha
    split at ha
    · cases ha
    · rename_i hy
      simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨g1, g2⟩ := pat_frag (b := true) (w := [2] ++ y ++ [9] ++ MU ++ [13]) (c := true) ht hp (by simp [armCode, hy])
      exact ⟨by simpa using frag_app pre g1, g2⟩
  | lit _ => simp [armE] at ha
  | or _ => simp [armE] at ha
  | pair _ _ => simp [armE] at ha

theorem arm1_frag {r1 r2 w : List UInt64} {p : Pat} {c : Nat} {toks : List Tok} (ht : TokT r1 toks)
    (hp : pat r1 = some (p, r2)) (ha : arm1 p = some (w, c)) : Frag w ∧ ∃ toks', TokT r2 toks' := by
  cases p with
  | ctr ws => exact armE_frag ht hp ha
  | con c ns => exact armE_frag ht hp ha
  | _ =>
    simp only [arm1] at ha
    obtain ⟨⟨w', c'⟩, h1, he⟩ := Option.map_eq_some_iff.1 ha
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he
    exact pat_frag ht hp h1

/-- the code `go` emits is a well-formed token buffer -/
theorem go_tok : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (sc : Bool) (out : List UInt64) (toks : List Tok),
    TokT ts toks → go f ts cs sc = some out → ∃ toks', TokT out toks'
  | 0, _, _, _, _, _, _, h => by simp [go] at h
  | f + 1, [], cs, sc, out, _, _, h => by
    simp only [go] at h; split at h
    · cases h; exact ⟨[], .nil⟩
    · cases h
  | f + 1, x :: xs, cs, sc, out, toks, ht, h => by
    simp only [go] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    have step : ∀ (pre : List UInt64) (cs' : List Nat) (sc' : Bool) (o' : List UInt64), go f r cs' sc' = some o' →
        Frag pre → ∃ toks', TokT (pre ++ o') toks' := by
      intro pre cs' sc' o' h1 h2
      obtain ⟨t1, h3⟩ := go_tok f r cs' sc' o' tr hr h1
      exact h2 _ _ h3
    have arm : ∀ (pre r1 : List UInt64) (p : Pat) (r2 w : List UInt64) (bb c' : Bool) (cs' : List Nat) (o' : List UInt64)
        (toks1 : List Tok), TokT r1 toks1 → pat r1 = some (p, r2) → armCode bb p = some (w, c') → go f r2 cs' false = some o' →
        Frag pre → ∃ toks', TokT (pre ++ w ++ o') toks' := by
      intro pre r1 p r2 w bb c' cs' o' toks1 h0 h1 h2 h3 h4
      obtain ⟨fw, t2, hr2⟩ := pat_frag h0 h1 h2
      obtain ⟨t3, h5⟩ := go_tok f r2 cs' false o' t2 hr2 h3
      exact frag_app h4 fw _ _ h5
    have armX : ∀ (pre r2 w : List UInt64) (cs' : List Nat) (o' : List UInt64),
        (Frag w ∧ ∃ toks', TokT r2 toks') → go f r2 cs' false = some o' → Frag pre → ∃ toks', TokT (pre ++ w ++ o') toks' := by
      intro pre r2 w cs' o' h1 h3 h4
      obtain ⟨fw, t2, hr2⟩ := h1
      obtain ⟨t3, h5⟩ := go_tok f r2 cs' false o' t2 hr2 h3
      exact frag_app h4 fw _ _ h5
    have arm2 : ∀ (pre r1 : List UInt64) (p q : Option (List UInt64)) (r2 : List UInt64) (bb : Bool) (cs' : List Nat)
        (o' : List UInt64) (toks1 : List Tok), TokT r1 toks1 → pat2 r1 = some (p, q, r2) → go f r2 cs' false = some o' →
        Frag pre → ∃ toks', TokT (pre ++ (armCode2 bb p q).1 ++ o') toks' := by
      intro pre r1 p q r2 bb cs' o' toks1 h0 h1 h3 h4
      obtain ⟨fw, t2, hr2⟩ := pat2_frag bb h0 h1
      obtain ⟨t3, h5⟩ := go_tok f r2 cs' false o' t2 hr2 h3
      exact frag_app h4 fw _ _ h5
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · split at h
        · obtain ⟨t1, hr1⟩ := tokL_tail hr (by decide) (by decide)
          rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
          · obtain ⟨⟨p, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨⟨w, c'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
            have := armX [13] r2 w _ o' (arm1_frag hr1 h1 h2) h3 (fk [13] (by decide))
            simpa using this
          · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
            · obtain ⟨⟨p, q, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
              have := arm2 [13] _ p q r2 true _ o' _ hr1 h1 h3 (fk [13] (by decide))
              simpa using this
            · cases h
        · cases h
      · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
        · cases h
        · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
          · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
            · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
              have := step ([13, 2] ++ MU2 ++ [9]) _ true o' h1
                (frag_app (frag_app (fk [13, 2] (by decide)) frag_MU2) (fk [9] (by decide)))
              simpa using this
            · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
              · cases h
              · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                have := step [15] _ true o' h1 (fk [15] (by decide))
                simpa using this
          · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
            · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
              have := step [6] _ true o' h1 (fk [6] (by decide))
              simpa using this
            · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
              · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
                · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                  have := step [7] _ true o' h1 (fk [7] (by decide))
                  simpa using this
                · cases h
              · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                exact step a cs true o' h1 fa
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
        · cases h
        · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have := step ([2] ++ MU ++ [9]) _ true o' h1 (frag_app (frag_app (fk [2] (by decide)) frag_MU) (fk [9] (by decide)))
          simpa using this
      · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
        · cases h
        · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
          · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
            · obtain ⟨⟨p, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨⟨w, c'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
              have := arm [] r p r2 w false c' _ o' _ hr h1 h2 h3 frag_nil
              simpa using this
            · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
              · obtain ⟨⟨p, q, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
                obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
                have := arm2 [] r p q r2 false _ o' _ hr h1 h3 frag_nil
                simpa using this
              · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
                · cases h
                · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
                  · obtain ⟨⟨p, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
                    obtain ⟨⟨w, c'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
                    obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
                    have := armX [] r2 w _ o' (armE_frag hr h1 h2) h3 frag_nil
                    simpa using this
                  · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                    have := step [18] cs false o' h1 (fk [18] (by decide))
                    simpa using this
          · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
            · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
              have := step [6] _ false o' h1 (fk [6] (by decide))
              simpa using this
            · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
              · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
                · cases h
                · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                  have := step [7] _ false o' h1 (fk [7] (by decide))
                  simpa using this
              · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
                · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
                  · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                    have := step [1] _ false o' h1 (fk [1] (by decide))
                    simpa using this
                  · cases h
                · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
                  exact step a cs false o' h1 fa

theorem ds0_tokWF {ts ts' : List UInt64} (ht : TokTW ts) (h : ds0 ts = some ts') : TokTW ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨toks, ht⟩ := ht
  unfold ds0 at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact ⟨⟨toks, ht⟩, by omega⟩
    · split at h
      · cases h
      obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · cases h2; exact ⟨go_tok _ _ _ _ _ _ ht h1, by omega⟩
      · cases h2
  · cases h


theorem okTagB_le (k : UInt64) (h : okTagB k.toNat = true) : k.toNat ≤ 47 ∨ k.toNat = 60 ∨ (129 ≤ k.toNat ∧ k.toNat ≤ 135) := by
  unfold okTagB okTag at h; simp at h; omega
theorem okTag_le (k : UInt64) (h : okTag k.toNat = true) : k.toNat ≤ 47 ∨ k.toNat = 60 := by
  unfold okTag at h; simp at h; omega

theorem split_sc (n : List UInt8) (r : List UInt64) :
    splitTok (14 :: ((n.flatMap fun b => [1, b.toUInt64]) ++ [0] ++ r)) =
      some (14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0], r) := by
  have e : (n.flatMap fun b => [1, b.toUInt64]) = (n.map UInt8.toUInt64).flatMap (fun c => [1, c]) := by
    simp [List.flatMap_map]
  rw [e]
  simp only [List.append_assoc, splitTok, show ¬ ((14 : UInt64) = 5) by decide,
    ite_false, ite_true, identTok_flat, Option.map_some, List.cons_append, List.nil_append]

/-- token words with the condition tokens (60-66) between whole tokens (`TokD`, `cmpDs`' input) and, if `p`, the propositional spellings (77-83; `TokC`, `ValSpec.vals`' input) -/
inductive TokCM (p : Bool) : List UInt64 → Prop
  | nil : TokCM p []
  | kw {r : List UInt64} (k : UInt64) : k ≠ 5 → k ≠ 14 → dsTag k.toNat = true → TokCM p r → TokCM p (k :: r)
  | num {r : List UInt64} (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → TokCM p r → TokCM p (5 :: bs ++ r)
  | id {r : List UInt64} (nm : List UInt64) : nm ≠ [] → NmB nm → TokCM p r → TokCM p (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r)
  | cm {r : List UInt64} (k : UInt64) : 60 ≤ k → (k ≤ 66 ∨ p = true ∧ 77 ≤ k ∧ k ≤ 83) → TokCM p r → TokCM p (k :: r)
abbrev TokC := TokCM true
abbrev TokD := TokCM false

/-- token words with pipeline tokens (52, 53), condition tokens (60-66, 77-83), the `fun` tokens (71-73) and, if `o`, the operator tokens (54, 55) and, if `c`, the token 86 (`::`) between
whole tokens: the output of the scope frame (`TokLO`), of the operator pass (`TokLG`), of the list stage (`TokLF`) and of the definition-form stage (`TokLP`) -/
inductive TokLQ (b o c : Bool) : List UInt64 → Prop
  | nil : TokLQ b o c []
  | kw {r : List UInt64} (t : UInt64) : t ≠ 5 → t ≠ 14 → dsTag t.toNat = true → TokLQ b o c r → TokLQ b o c (t :: r)
  | num {r : List UInt64} (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → TokLQ b o c r → TokLQ b o c (5 :: bs ++ r)
  | id {r : List UInt64} (nm : List UInt64) : nm ≠ [] → NmB nm → TokLQ b o c r → TokLQ b o c (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r)
  | pp {r : List UInt64} (t : UInt64) : (t = 52 ∨ t = 53) → TokLQ b o c r → TokLQ b o c (t :: r)
  | op {r : List UInt64} (t : UInt64) : o = true → (t = 54 ∨ t = 55) → TokLQ b o c r → TokLQ b o c (t :: r)
  | cm {r : List UInt64} (t : UInt64) : 60 ≤ t → NanoMain.CmU t → TokLQ b o c r → TokLQ b o c (t :: r)
  | fn {r : List UInt64} (t : UInt64) : b = true → 71 ≤ t → t ≤ 73 → TokLQ b o c r → TokLQ b o c (t :: r)
  | cn {r : List UInt64} (t : UInt64) : c = true → (t = 86 ∨ t = 87) → TokLQ b o c r → TokLQ b o c (t :: r)
abbrev TokLP := TokLQ false false false
abbrev TokLF := TokLQ true false false
abbrev TokLG := TokLQ true false true
abbrev TokLO := TokLQ true true true

/-- what the frame gives: whole tokens of `TokLO`, and `@&` (67) -/
inductive TokL7 : List UInt64 → Prop
  | nil : TokL7 []
  | tk {r : List UInt64} (a : List UInt64) : SmlSpec.TkW a → ((∀ r, TokLO r → TokLO (a ++ r)) ∨ a = [67]) → TokL7 r → TokL7 (a ++ r)
theorem TokL7.toks {ts : List UInt64} (h : TokL7 ts) : ∃ L, L.flatten = ts ∧ SmlSpec.Tks L ∧ SmlSpec.All (fun a => (∀ r, TokLO r → TokLO (a ++ r)) ∨ a = [67]) L := by
  induction h with
  | nil => exact ⟨[], rfl, SmlSpec.tks_nil, SmlSpec.all_nil⟩
  | tk a h1 h2 _ ih => obtain ⟨L, rfl, h3, h4⟩ := ih; exact ⟨a :: L, rfl, SmlSpec.tks_cons.2 ⟨h1, h3⟩, SmlSpec.all_cons.2 ⟨h2, h4⟩⟩
/-- a name without a dot that is no word of the prelude is a token -/
theorem nm_own {nm : List UInt64} (h1 : nm ≠ []) (h2 : NmB nm) : ∀ r, TokLO r → TokLO (14 :: nm.flatMap (fun c => [1, c]) ++ [0] ++ r) := fun r h => by simpa using TokLQ.id nm h1 h2 h
theorem own_tok : SmlSpec.Own (fun a => ∀ r, TokLO r → TokLO (a ++ r)) where
  ks := fun k hk r h => .kw k (by rintro rfl; revert hk; decide) (by rintro rfl; revert hk; decide) (by
    rcases (by simpa using hk) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) h
  nm := fun a ha => by
    rcases (by simpa using ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact nm_own (nm := [37, 117]) (by simp) (by decide)
    · exact nm_own (nm := [37, 103]) (by simp) (by decide)
    · exact nm_own (nm := [37, 104]) (by simp) (by decide)
    · exact nm_own (nm := [37, 121]) (by simp) (by decide)
    · exact nm_own (nm := [37, 122]) (by simp) (by decide)
    · exact nm_own (nm := [79, 112, 116, 105, 111, 110]) (by simp) (by decide)
    · exact nm_own (nm := [37, 116]) (by simp) (by decide)
    · exact nm_own (nm := [37, 116, 46, 37, 121]) (by simp) (by decide)
    · exact nm_own (nm := [37, 116, 46, 37, 122]) (by simp) (by decide)
  tn := fun k => by
    have e : SmlSpec.tn k = 14 :: (37 :: List.replicate (k + 1) 112).flatMap (fun c => [1, c]) ++ [0] := by
      simp [SmlSpec.tn, SmlSpec.T0, List.flatMap_def]
    rw [e]; refine nm_own (by simp) ⟨fun c hc => ?_, fun hm => ?_⟩
    · simp only [List.mem_cons, List.mem_replicate] at hc; rcases hc with rfl | ⟨-, rfl⟩ <;> decide
    · have : ∀ w ∈ preW.map (·.map UInt8.toUInt64), w.head? ≠ some 37 := by decide
      exact this _ hm rfl
/-- the small forms: the output is a token buffer without `@&` -/
theorem sml_tokWF {ts o : List UInt64} (ht : TokL7 ts) (h : SmlSpec.sml ts = some o) : TokLO o := by
  obtain ⟨L, rfl, h1, h2⟩ := ht.toks
  obtain ⟨R, rfl, h3⟩ := SmlSpec.sml_all own_tok h1 h2 h
  clear h
  induction R with
  | nil => exact .nil
  | cons a R ih => obtain ⟨h4, h5⟩ := SmlSpec.all_cons.1 h3; exact h4 _ (ih h5)

/-- the scope frame removes the scope markers: its output is a token buffer with pipeline,
condition and `fun` tokens, and `@&` -/
theorem frame_tokWF {ts : List UInt64} (ht : NanoMain.TokLM ts) : ∀ f ph st b, frame f ts ph st = some b → TokL7 b := by
  induction ht with
  | nil =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f => simp [frame] at h; subst h; exact .nil
  | @kw r k h5 h14 hok _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      have hk := dsTag_le hok
      have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at hk)
      simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, h5, h14, ite_false] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .tk [k] (SmlSpec.tkW_one h5 h14) (.inl fun _ h => .kw k h5 h14 hok h) (ih f 1 st b' h1)
  | @num r bs h8 hb _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      simp only [List.cons_append, frame, show ¬ ((5 : UInt64) = 48) by decide, show ¬ ((5 : UInt64) = 49) by decide,
        show ¬ ((5 : UInt64) = 50) by decide, show ¬ ((5 : UInt64) = 51) by decide, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, ite_true, List.length_append, h8] at h
      rw [ite_eq_left (by omega)] at h
      have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      simp only [e1, e2] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .tk (5 :: bs) (SmlSpec.splitTok_tkW (l := 5 :: bs ++ r) (r := r) (by simp [splitTok, h8, e1, e2])) (.inl fun _ h => .num bs h8 hb h) (ih f 1 st b' h1)
  | @id r nm hne hnb _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      simp only [List.cons_append, frame, show ¬ ((14 : UInt64) = 48) by decide, show ¬ ((14 : UInt64) = 49) by decide,
        show ¬ ((14 : UInt64) = 50) by decide, show ¬ ((14 : UInt64) = 51) by decide, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
        Option.map_some] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .tk (14 :: nm.flatMap (fun c => [1, c]) ++ [0]) (SmlSpec.splitTok_tkW (l := 14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r) (r := r) (by simp [splitTok, identTok_flat])) (.inl fun _ h => by simpa using TokLQ.id nm hne hnb h) (ih f 1 st b' h1)
  | @sc r o n _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      unfold LexSpec.scopeTok at h
      split at h
      · cases o
        · simp (config := {decide := true}) only [ite_false, ite_true, List.singleton_append, frame] at h
          (repeat' (split at h)) <;> first | exact ih _ _ _ _ h | cases h
        · simp (config := {decide := true}) only [ite_false, ite_true, List.singleton_append, frame] at h
          (repeat' (split at h)) <;> first | exact ih _ _ _ _ h | cases h
      · cases o
        · simp (config := {decide := true}) only [ite_false, ite_true, List.cons_append, frame,
            split_sc] at h
          split at h
          · exact ih _ _ _ _ h
          · cases h
        · simp (config := {decide := true}) only [ite_false, ite_true, List.cons_append, frame] at h
          split at h
          · simp only [split_sc] at h; exact ih _ _ _ _ h
          · cases h
  | @pp r k hk _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 ∧ k ≠ 5 ∧ k ≠ 14 := by rcases hk with rfl | rfl <;> decide
      simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2.1, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, n.2.2.2.2.1, n.2.2.2.2.2, ite_false] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .tk [k] (SmlSpec.tkW_one n.2.2.2.2.1 n.2.2.2.2.2) (.inl fun _ h => .pp k hk h) (ih f 1 st b' h1)
  | @op r k hk _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 ∧ k ≠ 5 ∧ k ≠ 14 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2.1, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, n.2.2.2.2.1, n.2.2.2.2.2, ite_false] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      refine .tk [k] (SmlSpec.tkW_one n.2.2.2.2.1 n.2.2.2.2.2) ?_ (ih f 1 st b' h1)
      rcases hk with hk | hk | hk | hk | hk
      · exact .inl fun _ h => .op k rfl (.inl hk) h
      · exact .inl fun _ h => .op k rfl (.inr hk) h
      · exact .inl fun _ h => .cn k rfl (.inl hk) h
      · exact .inl fun _ h => .cn k rfl (.inr hk) h
      · exact .inr (by rw [hk])
  | @cm r k l u _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      have l' := UInt64.le_iff_toNat_le.1 l
      simp only [UInt64.reduceToNat] at l'
      have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 ∧ k ≠ 5 ∧ k ≠ 14 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at l')
      simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2.1, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, n.2.2.2.2.1, n.2.2.2.2.2, ite_false] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .tk [k] (SmlSpec.tkW_one n.2.2.2.2.1 n.2.2.2.2.2) (.inl fun _ h => .cm k l u h) (ih f 1 st b' h1)
  | @fn r k l u _ ih =>
    intro f ph st b h
    cases f with
    | zero => simp [frame] at h
    | succ f =>
      have l' := UInt64.le_iff_toNat_le.1 l
      simp only [UInt64.reduceToNat] at l'
      have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 ∧ k ≠ 5 ∧ k ≠ 14 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at l')
      simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2.1, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, n.2.2.2.2.1, n.2.2.2.2.2, ite_false] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .tk [k] (SmlSpec.tkW_one n.2.2.2.2.1 n.2.2.2.2.2) (.inl fun _ h => .fn k rfl l u h) (ih f 1 st b' h1)
  | pr _ hp _ _ _ _ => cases hp

/-! ### the propositional spellings (`PropSpec.props`) are removed first -/

/-- one step on a one-word token of the lexer -/
theorem props_one {k : UInt64} {d m d' m' : Nat} {w : List UInt64} (h : PropSpec.one [k] d m = some (w, d', m')) :
    w = [k] ∧ (k ≠ 84 ∧ k ≠ 85) := by
  simp only [PropSpec.one] at h
  by_cases h6 : k = 6
  · subst h6; cases h; exact ⟨by decide, by decide⟩
  by_cases h7 : k = 7
  · subst h7; cases h; exact ⟨by decide, by decide⟩
  by_cases h1 : k = 1
  · subst h1; cases h; exact ⟨by decide, by decide⟩
  by_cases h32 : k = 32
  · subst h32; cases h; exact ⟨by decide, by decide⟩
  simp only [h6, h7, h1, h32, ite_false] at h
  split at h
  · cases h
  · rename_i hn; split at h <;> cases h <;> exact ⟨rfl, fun e => hn (.inl e), fun e => hn (.inr (.inl e))⟩

theorem props_go : ∀ {ts : List UInt64}, NanoMain.TokLX ts → ∀ f d m o, PropSpec.go f ts d m = some o → NanoMain.TokLM o := by
  -- a one-word token `k` 
  have key : ∀ (k : UInt64) (r : List UInt64), k ≠ 5 → k ≠ 14 → (∀ o, NanoMain.TokLM o → (k ≠ 84 ∧ k ≠ 85) → NanoMain.TokLM (k :: o)) →
      (∀ f d m o, PropSpec.go f r d m = some o → NanoMain.TokLM o) → ∀ f d m o, PropSpec.go f (k :: r) d m = some o → NanoMain.TokLM o := by
    intro k r h5 h14 hk ih f d m o h
    cases f with
    | zero => simp [PropSpec.go] at h
    | succ f =>
      simp only [PropSpec.go, splitTok, h5, h14, ite_false, Option.bind_some] at h
      obtain ⟨⟨w, d', m'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, h84⟩ := props_one h1
      exact hk o' (ih _ _ _ _ h2) h84
  intro ts ht
  induction ht with
  | nil => intro f d m o h; cases f <;> simp [PropSpec.go] at h; subst h; exact .nil
  | @kw r k h5 h14 hok _ ih =>
    refine key k r h5 h14 (fun o ho _ => ?_) ih
    exact .kw k h5 h14 hok ho
  | @num r bs h8 hb _ ih =>
    intro f d m o h
    cases f with
    | zero => simp [PropSpec.go] at h
    | succ f =>
      have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      simp only [List.cons_append, PropSpec.go, splitTok, ite_true, List.length_append, h8] at h
      rw [ite_eq_left (by omega), e1, e2] at h
      match bs, h8 with
      | x :: bs, h8 =>
        simp only [Option.bind_some, PropSpec.one] at h
        obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .num (x :: bs) h8 hb (ih _ _ _ _ h2)
  | @id r nm hne hnb _ ih =>
    intro f d m o h
    cases f with
    | zero => simp [PropSpec.go] at h
    | succ f =>
      simp only [List.cons_append, PropSpec.go, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
        Option.map_some, Option.bind_some] at h
      match nm, hne, hnb with
      | [], hne, _ => exact absurd rfl hne
      | x :: nm, hne, hnb =>
        simp only [List.flatMap_cons, List.cons_append, PropSpec.one, Option.bind_some] at h
        obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
        have := NanoMain.TokLB.id (p := false) (x :: nm) hne hnb (ih _ _ _ _ h2)
        simpa using this
  | @sc r o n _ ih =>
    intro f d m out h
    unfold LexSpec.scopeTok at h
    split at h
    · rename_i hn
      revert h
      cases o <;> intro h
      · refine key _ r (by decide) (by decide) (fun o' ho _ => ?_) ih f d m out h
        have := NanoMain.TokLB.sc (p := false) false n ho; unfold LexSpec.scopeTok at this; rw [ite_eq_left hn] at this; exact this
      · refine key _ r (by decide) (by decide) (fun o' ho _ => ?_) ih f d m out h
        have := NanoMain.TokLB.sc (p := false) true n ho; unfold LexSpec.scopeTok at this; rw [ite_eq_left hn] at this; exact this
    · -- a named scope: the marker, then the name
      rename_i hn
      have id2 : ∀ f d m o', PropSpec.go f (14 :: ((n.flatMap fun b => [1, b.toUInt64]) ++ [0] ++ r)) d m = some o' →
          ∃ o'', o' = 14 :: ((n.flatMap fun b => [1, b.toUInt64]) ++ [0]) ++ o'' ∧ NanoMain.TokLM o'' := by
        intro f d m o' h
        cases f with
        | zero => simp [PropSpec.go] at h
        | succ f =>
          simp only [PropSpec.go, split_sc, Option.bind_some] at h
          match n, hn with
          | [], hn => exact absurd rfl hn
          | x :: n, _ =>
            simp only [List.flatMap_cons, List.cons_append, PropSpec.one, Option.bind_some] at h
            obtain ⟨o'', h2, rfl⟩ := Option.map_eq_some_iff.1 h
            exact ⟨o'', by simp, ih _ _ _ _ h2⟩
      cases f with
      | zero => simp [PropSpec.go] at h
      | succ f =>
        revert h
        cases o <;> intro h
        all_goals
          simp (config := {decide := true}) only [List.cons_append, PropSpec.go, splitTok, ite_false, ite_true, Option.bind_some] at h
          obtain ⟨⟨w, d', m'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨rfl, -⟩ := props_one h1
          obtain ⟨o'', rfl, ho⟩ := id2 _ _ _ _ (by simpa using h2)
          first
          | (have := NanoMain.TokLB.sc (p := false) false n ho; unfold LexSpec.scopeTok at this; rw [ite_eq_right hn] at this; simpa using this; done)
          | (have := NanoMain.TokLB.sc (p := false) true n ho; unfold LexSpec.scopeTok at this; rw [ite_eq_right hn] at this; simpa using this; done)
  | @pp r k hk _ ih =>
    refine key k r (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide) (fun o ho _ => ?_) ih
    exact .pp k hk ho
  | @op r k hk _ ih =>
    refine key k r (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) (fun o ho _ => ?_) ih
    exact .op k hk ho
  | @cm r k l u _ ih =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    refine key k r (by rintro rfl; simp at l') (by rintro rfl; simp at l') (fun o ho _ => ?_) ih
    exact .cm k l u ho
  | @fn r k l u _ ih =>
    have l' := UInt64.le_iff_toNat_le.1 l; have u' := UInt64.le_iff_toNat_le.1 u
    simp only [UInt64.reduceToNat] at l' u'
    refine key k r (by rintro rfl; simp at l') (by rintro rfl; simp at l') (fun o ho _ => ?_) ih
    exact .fn k l u ho
  | @pr r k _ l u _ ih =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    refine key k r (by rintro rfl; simp at l') (by rintro rfl; simp at l') (fun o ho h84 => ?_) ih
    have h84' : k.toNat < 84 := by
      have a := UInt64.le_iff_toNat_le.1 (by assumption : k ≤ 85); have b : k.toNat ≠ 84 := fun e => h84.1 (UInt64.toNat_inj.1 e); have c : k.toNat ≠ 85 := fun e => h84.2 (UInt64.toNat_inj.1 e); simp at a; omega
    exact .cm k (UInt64.le_iff_toNat_le.2 (by simp; omega)) (.inr ⟨l, UInt64.le_iff_toNat_le.2 (by simp; omega)⟩) ho

/-- the output has none of the propositional tokens -/
theorem props_tokWF {ts o : List UInt64} (ht : NanoMain.TokLX ts) (h : PropSpec.props ts = some o) : NanoMain.TokLM o :=
  props_go ht _ _ _ _ h

/-! ### the operator pass (`OpSpec.ops`) removes the operator tokens -/

/-- a piece of token words without operator tokens -/
def FragO (a : List UInt64) : Prop := ∀ r, TokLG r → TokLG (a ++ r)
theorem fragO_nil : FragO [] := fun _ h => h
theorem fragO_app {a b : List UInt64} (ha : FragO a) (hb : FragO b) : FragO (a ++ b) := fun r h => by
  simpa using ha _ (hb r h)
theorem fragO6 : FragO [6] := fun _ h => TokLQ.kw 6 (by decide) (by decide) (by decide) h

/-- the end of a prefix operator's rewrite is whole tokens -/
theorem close_frag (c : Nat) : FragO (OpSpec.close c) := fun r h => by
  have h7 : TokLG (7 :: r) := .kw 7 (by decide) (by decide) (by decide) h
  have h5 : TokLG ([5, 255, 255, 255, 255, 255, 255, 255, 255, 7] ++ r) :=
    TokLQ.num [255, 255, 255, 255, 255, 255, 255, 255] rfl (by decide) h7
  have h2 : TokLG ([22, 5, 255, 255, 255, 255, 255, 255, 255, 255, 7] ++ r) := .kw 22 (by decide) (by decide) (by decide) h5
  unfold OpSpec.close
  split
  · exact .kw 26 (by decide) (by decide) (by decide) (.kw 6 (by decide) (by decide) (by decide) (TokLQ.num [255, 255, 255, 255, 255, 255, 255, 255] rfl (by decide)
      (.kw 8 (by decide) (by decide) (by decide) (.kw 3 (by decide) (by decide) (by decide) (.kw 7 (by decide) (by decide) (by decide) h7)))))
  split
  · exact .kw 11 (by decide) (by decide) (by decide) (TokLQ.num [1, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) h2)
  · exact h2

theorem oppop_frag (s : Bool) : ∀ cs : List Nat, FragO (OpSpec.pop s cs).1
  | [] => fragO_nil
  | c :: r => by
    simp only [OpSpec.pop]
    split
    · exact fragO_nil
    · exact fragO_app (close_frag c) (oppop_frag s r)

/-- the first token of the frame's output: a whole token, a pipeline, condition or `fun` token (`FragO`), or an operator token -/
theorem splitO {ts : List UInt64} (ht : TokLO ts) (hne : ts ≠ []) :
    ∃ a rest, splitTok ts = some (a, rest) ∧ ts = a ++ rest ∧ TokLO rest ∧ (FragO a ∨ a = [54] ∨ a = [55]) := by
  cases ht with
  | nil => exact absurd rfl hne
  | @kw r k h5 h14 hok h0 =>
    exact ⟨[k], r, by simp [splitTok, h5, h14], rfl, h0, .inl fun _ h => .kw k h5 h14 hok h⟩
  | @num r bs h8 hb h0 =>
    have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    refine ⟨5 :: bs, r, ?_, by simp, h0, .inl (fun r' hr => by simpa using TokLQ.num bs h8 hb hr)⟩
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega)]; simp only [e1, e2]
  | @id r nm hn hnb h0 =>
    refine ⟨14 :: nm.flatMap (fun c => [1, c]) ++ [0], r, ?_, by simp, h0,
      .inl (fun r' hr => by simpa using TokLQ.id nm hn hnb hr)⟩
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some]
  | @pp r k hk h0 =>
    refine ⟨[k], r, ?_, rfl, h0, .inl fun _ h => .pp k hk h⟩
    rcases hk with rfl | rfl <;> simp [splitTok]
  | @op r k _ hk h0 => 
    rcases hk with rfl | rfl
    · exact ⟨[54], r, by simp [splitTok], rfl, h0, .inr (.inl rfl)⟩
    · exact ⟨[55], r, by simp [splitTok], rfl, h0, .inr (.inr rfl)⟩
  | @cn r t _ ht h0 => exact ⟨[t], r, by rcases ht with rfl | rfl <;> simp [splitTok], rfl, h0, .inl fun _ h => .cn t rfl ht h⟩
  | @cm r k l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    exact ⟨[k], r, by simp [splitTok, n5, n14], rfl, h0, .inl fun _ h => .cm k l u h⟩
  | @fn r k _ l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    exact ⟨[k], r, by simp [splitTok, n5, n14], rfl, h0, .inl fun _ h => .fn k rfl l u h⟩

/-- the operator of a cell is a whole token -/
theorem tail_dot {r : List UInt64} (h : TokLO r) (hd : r.head? = some 55) : TokLO r.tail := by
  cases h with
  | nil => cases hd
  | kw t _ _ hk _ => simp only [List.head?_cons, Option.some.injEq] at hd; subst hd; exact absurd hk (by decide)
  | num => simp at hd
  | id => simp at hd
  | pp t hk _ => simp only [List.head?_cons, Option.some.injEq] at hd; subst hd; exact absurd hk (by decide)
  | op _ _ _ h => exact h
  | cm t l _ _ => simp only [List.head?_cons, Option.some.injEq] at hd; subst hd; exact absurd l (by decide)
  | fn t _ l _ _ => simp only [List.head?_cons, Option.some.injEq] at hd; subst hd; exact absurd l (by decide)
  | cn t _ hk _ => simp only [List.head?_cons, Option.some.injEq] at hd; subst hd; exact absurd hk (by decide)

/-! ### dotted names and brackets -/

/-- the words after the `14` of an identifier, then whole tokens -/
def TailO (ts : List UInt64) : Prop := ∃ nm r, nm ≠ [] ∧ (∀ b ∈ nm, b.toNat < 256) ∧ TokLO r ∧
  ts = nm.flatMap (fun c => [1, c]) ++ 0 :: r

theorem splitId {ts a r : List UInt64} (ht : TokLO ts) (h : splitTok ts = some (a, r)) (h14 : a.head? = some 14) :
    ∃ nm, nm ≠ [] ∧ NmB nm ∧ a = 14 :: nm.flatMap (fun c => [1, c]) ++ [0] := by
  cases ht with
  | nil => simp [splitTok] at h
  | id nm hn hb _ =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨nm, hn, hb, by simp⟩
  | num bs h8 _ _ =>
    simp only [List.cons_append, splitTok, ite_true] at h; split at h
    · cases h; simp at h14
    · cases h
  | kw t h5 hf => simp only [splitTok, h5, hf, ite_false] at h; cases h; simp at h14; exact absurd h14 hf
  | pp t hk => rcases hk with rfl | rfl <;> (simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14)
  | op t _ hk => rcases hk with rfl | rfl <;> (simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14)
  | cn t _ hk => rcases hk with rfl | rfl <;> (simp [splitTok] at h; obtain ⟨rfl, -⟩ := h; simp at h14)
  | cm t l u =>
    have l' := UInt64.le_iff_toNat_le.1 l; simp only [UInt64.reduceToNat] at l'
    have n5 : t ≠ 5 := by intro e; subst e; simp at l'
    have n14 : t ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false] at h; cases h; simp at h14; exact absurd h14 n14
  | fn t _ l u =>
    have l' := UInt64.le_iff_toNat_le.1 l; simp only [UInt64.reduceToNat] at l'
    have n5 : t ≠ 5 := by intro e; subst e; simp at l'
    have n14 : t ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false] at h; cases h; simp at h14; exact absurd h14 n14

/-- the first token and the rest -/
theorem splitQ {b o c : Bool} {ts a r : List UInt64} (ht : TokLQ b o c ts) (h : splitTok ts = some (a, r)) :
    TokLQ b o c r ∧ ∀ r', TokLQ b o c r' → TokLQ b o c (a ++ r') := by
  cases ht with
  | nil => simp [splitTok] at h
  | id nm hn hb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨h0, fun r' hr => by simpa using TokLQ.id nm hn hb hr⟩
  | num bs h8 hb h0 =>
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h
    have e1 : ∀ r : List UInt64, (bs ++ r).take 8 = bs := fun _ => List.take_left' h8
    have e2 : ∀ r : List UInt64, (bs ++ r).drop 8 = r := fun _ => List.drop_left' h8
    simp only [e1, e2] at h; cases h
    exact ⟨h0, fun r' hr => by simpa using TokLQ.num bs h8 hb hr⟩
  | kw t h5 hf hk h0 => simp only [splitTok, h5, hf, ite_false] at h; cases h; exact ⟨h0, fun _ hr => .kw t h5 hf hk hr⟩
  | pp t hk h0 =>
    have n : t ≠ 5 ∧ t ≠ 14 := by rcases hk with rfl | rfl <;> decide
    simp only [splitTok, n.1, n.2, ite_false] at h; cases h; exact ⟨h0, fun _ hr => .pp t hk hr⟩
  | op t ho hk h0 =>
    have n : t ≠ 5 ∧ t ≠ 14 := by rcases hk with rfl | rfl <;> decide
    simp only [splitTok, n.1, n.2, ite_false] at h; cases h; exact ⟨h0, fun _ hr => .op t ho hk hr⟩
  | cn t hc ht h0 =>
    simp only [splitTok, show ¬ t = 5 by rintro rfl; revert ht; decide, show ¬ t = 14 by rintro rfl; revert ht; decide, ite_false] at h
    cases h; exact ⟨h0, fun _ hr => .cn t hc ht hr⟩
  | cm t l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l; simp only [UInt64.reduceToNat] at l'
    have n5 : t ≠ 5 := by intro e; subst e; simp at l'
    have n14 : t ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false] at h; cases h; exact ⟨h0, fun _ hr => .cm t l u hr⟩
  | fn t hb l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l; simp only [UInt64.reduceToNat] at l'
    have n5 : t ≠ 5 := by intro e; subst e; simp at l'
    have n14 : t ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false] at h; cases h; exact ⟨h0, fun _ hr => .fn t hb l u hr⟩

/-- the tail after a one-word token -/
theorem tail_one {b o c : Bool} {ts : List UInt64} {k : UInt64} (ht : TokLQ b o c ts) (h : ts.head? = some k) (h5 : k ≠ 5) (h14 : k ≠ 14) :
    TokLQ b o c ts.tail := by
  cases ts with
  | nil => simp at h
  | cons x l => simp at h; subst h; exact (splitQ ht (a := [x]) (r := l) (by simp [splitTok, h5, h14])).1

theorem bool_tok (k : UInt64) (r : List UInt64) (h : TokLO r) : TokLO (DotSpec.bool k ++ r) := by
  unfold DotSpec.bool; split
  · exact TokLQ.id [37] (by decide) (by decide) h
  split
  · exact TokLQ.id [37, 46, 37, 116] (by decide) (by decide) h
  · exact TokLQ.id [37, 46, 37, 102] (by decide) (by decide) h
theorem fldN_tok {nm : List UInt64} (hb : ∀ b ∈ nm, b.toNat < 256) {k : Nat} (hk : k ≤ 9) (r : List UInt64) (h : TokLO r) : TokLO (DotSpec.fldN (14 :: nm.flatMap (fun c => [1, c]) ++ [0]) k ++ r) := by
  have hc : (48 + UInt64.ofNat k).toNat < 256 := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp; omega
  have B : ∀ b ∈ nm ++ [64, 48 + UInt64.ofNat k], b.toNat < 256 := by
    intro b hb'; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | rfl | rfl
    · exact hb b h
    · decide
    · exact hc
  have dl : (14 :: (nm.flatMap (fun c => [1, c]) ++ [0])).dropLast = 14 :: nm.flatMap (fun c => [1, c]) := by rw [← List.cons_append]; exact List.dropLast_concat
  have := TokLQ.id (b := true) (o := true) (c := true) (nm ++ [64, 48 + UInt64.ofNat k]) (by simp) (nmB_at B (by simp)) h
  simpa [DotSpec.fldN, dl] using this
theorem cty_tok {ts w r : List UInt64} (ht : TokLO ts) (h : DotSpec.cty ts = some (w, r)) : TokLO r ∧ ∀ r', TokLO r' → TokLO (w ++ r') := by
  have one : ∀ {ts w r : List UInt64}, TokLO ts → ((splitTok ts).bind fun (a, r) => if a = [3] ∨ (a.head? = some 14 ∧ a ≠ DotSpec.OPTW) then some (a, r) else if a = [113] then some (DotSpec.bool 113, r) else none) = some (w, r) →
      TokLO r ∧ ∀ r', TokLO r' → TokLO (w ++ r') := by
    intro ts w r ht h
    obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := splitQ ht hs
    dsimp only at h; split at h
    · cases h; exact ⟨h1, h2⟩
    split at h
    · cases h; exact ⟨h1, fun r' hr => bool_tok _ _ hr⟩
    · cases h
  unfold DotSpec.cty at h; dsimp only at h; split at h
  · rename_i a r0 hs
    split at h
    · obtain ⟨⟨w', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h; cases he
      obtain ⟨g1, g2⟩ := one (splitQ ht hs).1 h1
      exact ⟨g1, fun r' hr => .kw 121 (by decide) (by decide) (by decide) (g2 _ hr)⟩
    · exact one ht h
  · cases h
theorem cnms_tok {nm : List UInt64} (hb : ∀ b ∈ nm, b.toNat < 256) : ∀ (f k : Nat) (ts : List UInt64) (k' : Nat) (w r : List UInt64), TokLO ts →
    DotSpec.cnms (14 :: nm.flatMap (fun c => [1, c]) ++ [0]) f k ts = some (k', w, r) → TokLO r ∧ ∀ r', TokLO r' → TokLO (w ++ r')
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, k, ts, k', w, r, ht, h => by
    unfold DotSpec.cnms at h
    obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := splitQ ht hs
    dsimp only at h; split at h
    · cases h; exact ⟨h1, fun r' hr => .kw 8 (by decide) (by decide) (by decide) hr⟩
    split at h
    · rename_i hc
      obtain ⟨⟨k2, w2, r2⟩, h3, he⟩ := Option.map_eq_some_iff.1 h; cases he
      obtain ⟨g1, g2⟩ := cnms_tok hb f _ _ _ _ _ h1 h3
      exact ⟨g1, fun r' hr => by rw [List.append_assoc, List.append_assoc]; exact h2 _ (fldN_tok hb hc.2.2 _ (g2 _ hr))⟩
    · cases h
theorem cgrp_tok {nm : List UInt64} (hb : ∀ b ∈ nm, b.toNat < 256) : ∀ (f k : Nat) (ts w r : List UInt64), TokLO ts →
    DotSpec.cgrp (14 :: nm.flatMap (fun c => [1, c]) ++ [0]) f k ts = some (w, r) → TokLO r ∧ ∀ r', TokLO r' → TokLO (w ++ r')
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, k, ts, w, r, ht, h => by
    unfold DotSpec.cgrp at h; split at h
    · cases h
    · rename_i f' e h0; injection h0 with h0; subst h0
      obtain ⟨⟨k1, w1, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨t, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨g1, g2⟩ := cnms_tok hb _ _ _ _ _ _ (tail_one ht rfl (by decide) (by decide)) h1
      obtain ⟨g3, g4⟩ := cty_tok g1 h2
      dsimp only at h; split at h
      · split at h
        · cases h
        obtain ⟨⟨w', r3⟩, h3, he⟩ := Option.map_eq_some_iff.1 h; cases he
        obtain ⟨g5, g6⟩ := cgrp_tok hb f _ _ _ _ (tail_one g3 rfl (by decide) (by decide)) h3
        refine ⟨g5, fun r' hr => ?_⟩
        have := TokLQ.kw (b := true) (o := true) (c := true) 6 (by decide) (by decide) (by decide) (g2 _ (g4 _ (.kw 7 (by decide) (by decide) (by decide) (g6 _ hr))))
        simpa using this
      · cases h
    · cases h; exact ⟨ht, fun _ h => h⟩
theorem bars_tok : ∀ (f : Nat) (ts w r : List UInt64), TokLO ts → DotSpec.bars f ts = some (w, r) → TokLO r ∧ ∀ r', TokLO r' → TokLO (w ++ r')
  | 0, ts, w, r, ht, h => by simp only [DotSpec.bars] at h; cases h; exact ⟨ht, fun _ h => h⟩
  | f + 1, ts, w, r, ht, h => by
    unfold DotSpec.bars at h; split at h
    · rename_i e; injection e with e; subst e
      obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
      have t1 := tail_one ht rfl (by decide) (by decide)
      obtain ⟨h1, h2⟩ := splitQ t1 hs
      dsimp only at h; split at h
      · cases h
      rename_i h14
      obtain ⟨nm, -, nb, rfl⟩ := splitId t1 hs (Decidable.not_not.1 h14)
      obtain ⟨⟨w1, r1⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨w2, r2⟩, h4, he⟩ := Option.map_eq_some_iff.1 h; cases he
      obtain ⟨g1, g2⟩ := cgrp_tok nb.1 _ _ _ _ _ h1 h3
      obtain ⟨g3, g4⟩ := bars_tok f _ _ _ g1 h4
      exact ⟨g3, fun r' hr => by rw [List.append_assoc, List.append_assoc]; exact h2 _ (g2 _ (g4 _ hr))⟩
    · cases h; exact ⟨ht, fun _ h => h⟩
theorem opt_tok {nm : List UInt64} (hn : nm ≠ []) (hb : NmB nm) (r : List UInt64) (h : TokLO r) : TokLO (DotSpec.opt (14 :: nm.flatMap (fun c => [1, c]) ++ [0]) ++ r) := by
  unfold DotSpec.opt; split
  · exact .kw 121 (by decide) (by decide) (by decide) h
  split
  · rename_i e
    rcases e with e | e <;> rw [e]
    · exact .id [37, 111, 46, 110, 111, 110, 101] (by decide) (by decide) h
    · exact .id [37, 111, 46, 115, 111, 109, 101] (by decide) (by decide) h
  · simpa using TokLQ.id nm hn hb h
theorem OPT_tok (r : List UInt64) (h : TokLO r) : TokLO (DotSpec.OPT ++ r) :=
  .kw 107 (by decide) (by decide) (by decide) (.id [37, 111] (by decide) (by decide) (.kw 106 (by decide) (by decide) (by decide) (.id [110, 111, 110, 101] (by decide) (by decide)
    (.id [115, 111, 109, 101] (by decide) (by decide) (.kw 6 (by decide) (by decide) (by decide) (.id [97] (by decide) (by decide) (.id [115, 111, 109, 101, 64, 49] (by decide) (by decide)
      (.kw 8 (by decide) (by decide) (by decide) (.kw 3 (by decide) (by decide) (by decide) (.kw 7 (by decide) (by decide) (by decide) h))))))))))
theorem BOOL_tok (r : List UInt64) (h : TokLO r) : TokLO (DotSpec.BOOL ++ r) :=
  .kw 107 (by decide) (by decide) (by decide) (.id [37] (by decide) (by decide) (.kw 116 (by decide) (by decide) (by decide)
    (.id [37, 102] (by decide) (by decide) (.id [37, 116] (by decide) (by decide) h))))

theorem classes_tok : ∀ (f : Nat) (ts : List UInt64) (z z' : UInt64) (r : List UInt64), TokLO ts → DotSpec.classes f ts z = some (z', r) → (z = 106 ∨ z = 116 ∨ z = 118) → TokLO r ∧ (z' = 106 ∨ z' = 116 ∨ z' = 118)
  | 0, _, _, _, _, _, h, _ => by simp [DotSpec.classes] at h
  | f + 1, [], _, _, _, _, h, _ => by simp [DotSpec.classes] at h
  | f + 1, k :: l, z, z', r, ht, h, hz => by
    simp only [DotSpec.classes] at h
    split at h
    · rename_i hk
      have tl : TokLO l := tail_one ht rfl (by rintro rfl; exact absurd hk.1 (by decide)) (by rintro rfl; exact absurd hk.1 (by decide))
      have hz' : (if k = 117 then (116 : UInt64) else if k = 118 ∧ z ≠ 116 then 118 else z) = 106 ∨ (if k = 117 then (116 : UInt64) else if k = 118 ∧ z ≠ 116 then 118 else z) = 116 ∨ (if k = 117 then (116 : UInt64) else if k = 118 ∧ z ≠ 116 then 118 else z) = 118 := by
        split
        · simp
        split
        · simp
        · exact hz
      split at h
      · exact classes_tok f _ _ _ _ (tail_one tl rfl (by decide) (by decide)) h hz'
      · cases h; exact ⟨tl, hz'⟩
    · cases h
theorem derive_tok {ts r : List UInt64} {z : UInt64} (ht : TokLO ts) (h : DotSpec.derive ts = some (z, r)) : TokLO r ∧ (z = 106 ∨ z = 116 ∨ z = 118) := by
  unfold DotSpec.derive at h; split at h
  · exact classes_tok _ _ _ _ _ (tail_one ht rfl (by decide) (by decide)) h (.inl rfl)
  · cases h; exact ⟨ht, .inl rfl⟩
theorem dgo_tok : ∀ (f : Nat) (ts : List UInt64) (c w : Bool) (o : List UInt64), TokLO ts → DotSpec.go f ts c w = some o →
    if c then TailO o else TokLO o
  | 0, _, _, _, _, _, h => by simp [DotSpec.go] at h
  | f + 1, ts, c, w, o, ht, h => by
    unfold DotSpec.go at h
    by_cases hne : ts = []
    · rw [ite_eq_left hne] at h
      rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨hcw, h⟩
      · cases h
      · cases h; cases c
        · exact .nil
        · simp at hcw
    rw [ite_eq_right hne] at h
    obtain ⟨⟨a, r⟩, hs, h'⟩ := Option.bind_eq_some_iff.1 h
    clear h; dsimp only at h'; have h := h'; clear h'
    have dl : ∀ l : List UInt64, (14 :: (l ++ [0])).dropLast = 14 :: l := fun l => by rw [← List.cons_append]; exact List.dropLast_concat
    obtain ⟨hr, hfa⟩ := splitQ ht hs
    have kw : ∀ t : UInt64, t ≠ 5 → t ≠ 14 → dsTag t.toNat = true → ∀ r, TokLO r → TokLO ([t] ++ r) := fun t a b c _ h => TokLQ.kw t a b c h
    have k6 := kw 6 (by decide) (by decide) (by decide)
    replace h := NanoMain.if_some h
    rcases h with ⟨h14, h⟩ | ⟨-, h⟩
    · obtain ⟨nm, hn, hb, rfl⟩ := splitId ht hs h14
      split at h
      · rename_i h55
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have T := dgo_tok f _ _ _ _ (tail_dot hr h55) h1
        rw [ite_eq_left rfl] at T
        obtain ⟨nm', r', hn', hb', hr', rfl⟩ := T
        have hb2 : ∀ b ∈ nm ++ 46 :: nm', b.toNat < 256 := by
          intro b hb3; rcases List.mem_append.1 hb3 with h | h
          · exact hb.1 b h
          · rcases List.mem_cons.1 h with rfl | h
            · decide
            · exact hb' b h
        cases c
        · have := TokLQ.id (b := true) (o := true) (c := true) (nm ++ 46 :: nm') (by simp) (nmB_dot hb2 (by simp)) hr'
          rw [ite_eq_right (by decide)]
          rw [ite_eq_right (by decide)]
          split
          · have := TokLQ.id (b := true) (o := true) (c := true) (37 :: 111 :: 46 :: nm') (by simp) (nmB_dot (by
              intro b hb3; simp only [List.mem_cons] at hb3
              rcases hb3 with rfl | rfl | rfl | h
              · decide
              · decide
              · decide
              · exact hb' b h) (by simp)) hr'
            simpa [DotSpec.ON] using this
          · simpa [dl] using this
        · rw [ite_eq_left rfl]
          refine ⟨nm ++ 46 :: nm', r', by simp, hb2, hr', ?_⟩
          rw [ite_eq_left rfl]; simp [List.dropLast_append_of_ne_nil]
      · obtain ⟨r', h0, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have hr' : TokLO r' := by
          split at h0
          · obtain ⟨⟨b, r2⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 h0
            exact (splitQ hr h2).1
          · cases h0; exact hr
        have T := dgo_tok f _ _ _ _ hr' h1
        rw [ite_eq_right (by decide)] at T
        cases c
        · rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact opt_tok hn hb _ T
        · rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨nm, o', hn, hb.1, T, by simp⟩
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨hcw, h⟩
    · cases h
    have hc : c = false := by cases c <;> simp_all
    subst hc
    rw [ite_eq_right (by decide)]
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨⟨n, r1⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      obtain ⟨n1, n2⟩ := splitQ hr h2
      have hq : TokLO (if r1.head? = some 106 then r1.tail else r1) := by
        split
        · rename_i e; exact tail_one n1 e (by decide) (by decide)
        · exact n1
      generalize (if r1.head? = some 106 then r1.tail else r1) = q at h hq
      obtain ⟨⟨w0, r0⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b1, b2⟩ := bars_tok (r.length + 1) q _ _ hq h0
      obtain ⟨⟨z, r3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d1, d2⟩ := derive_tok b1 h3
      dsimp only at h
      rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have T := dgo_tok f _ _ _ _ d1 h1
        rw [ite_eq_right (by decide)] at T
        have := kw 107 (by decide) (by decide) (by decide) _ (n2 _ (kw z (by rcases d2 with h | h | h <;> rw [h] <;> decide) (by rcases d2 with h | h | h <;> rw [h] <;> decide) (by rcases d2 with h | h | h <;> rw [h] <;> decide) _ (b2 _ T)))
        simpa using this
      · cases h
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ hr h1
      rw [ite_eq_left rfl] at T
      obtain ⟨nm', r', hn', hb', hr', rfl⟩ := T
      have := TokLQ.id (b := true) (o := true) (c := true) (46 :: nm') (by simp) (nmB_dot (by
        intro b h; rcases List.mem_cons.1 h with rfl | h
        · decide
        · exact hb' b h) (by simp)) hr'
      simpa using this
    replace h := NanoMain.if_some h
    rcases h with ⟨h3, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ (tail_one hr h3.2 (by decide) (by decide)) h1
      rw [ite_eq_right (by decide)] at T
      rcases h3.1 with rfl | rfl
      · exact kw 3 (by decide) (by decide) (by decide) _ (TokLQ.op 55 rfl (.inr rfl) T)
      · exact kw 7 (by decide) (by decide) (by decide) _ (TokLQ.op 55 rfl (.inr rfl) T)
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ hr h1
      rw [ite_eq_right (by decide)] at T
      exact bool_tok _ _ T
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ hr h1
      rw [ite_eq_right (by decide)] at T
      refine k6 _ ?_
      split
      · exact kw 104 (by decide) (by decide) (by decide) _ T
      · exact kw 100 (by decide) (by decide) (by decide) _ T
    replace h := NanoMain.if_some h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ hr h1
      rw [ite_eq_right (by decide)] at T
      exact k6 _ (kw 102 (by decide) (by decide) (by decide) _ T)
    replace h := NanoMain.if_some h
    rcases h with ⟨ha, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ hr h1
      rw [ite_eq_right (by decide)] at T
      have T7 := kw 7 (by decide) (by decide) (by decide) _ T
      rcases ha with rfl | rfl
      · exact kw 101 (by decide) (by decide) (by decide) _ T7
      · exact kw 103 (by decide) (by decide) (by decide) _ T7
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := dgo_tok f _ _ _ _ hr h1
      rw [ite_eq_right (by decide)] at T
      exact hfa _ T

/-- a name token -/
def NamO (n : List UInt64) : Prop := ∃ nm : List UInt64, nm ≠ [] ∧ NmB nm ∧ n = 14 :: nm.flatMap (fun c => [1, c]) ++ [0]
theorem NamO.app {n r : List UInt64} (h : NamO n) (hr : TokLO r) : TokLO (n ++ r) := by
  obtain ⟨nm, h1, h2, rfl⟩ := h; simpa using TokLQ.id nm h1 h2 hr
theorem name_tok {ts n r : List UInt64} (ht : TokLO ts) (h : TypSpec.name ts = some (n, r)) : NamO n ∧ TokLO r := by
  unfold TypSpec.name at h; obtain ⟨⟨a, r'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h; split at h
  · cases h; rename_i h14; exact ⟨splitId ht h1 h14, (splitQ ht h1).1⟩
  · cases h
/-- whole tokens -/
def FrO (a : List UInt64) : Prop := ∀ r, TokLO r → TokLO (a ++ r)
theorem FrO.app {a b : List UInt64} (ha : FrO a) (hb : FrO b) : FrO (a ++ b) := fun r h => by rw [List.append_assoc]; exact ha _ (hb _ h)
theorem FrO.kw (t : UInt64) (h1 : t ≠ 5) (h2 : t ≠ 14) (h3 : dsTag t.toNat = true) : FrO [t] := fun _ h => TokLQ.kw t h1 h2 h3 h
theorem NamO.fr {n : List UInt64} (h : NamO n) : FrO n := fun _ hr => h.app hr
theorem plet_fr {k : Nat} (hk : k ≤ 9) (last : Bool) {x : List UInt64} (hx : NamO x) : FrO (DotSpec.plet k last x) := by
  have hv : ∀ l : List UInt64, l = [] ∨ l = [36] → NamO ([14, 1, 64, 1, 36] ++ [1, 46, 1, 48 + UInt64.ofNat k] ++ l.flatMap (fun c => [1, c]) ++ [0]) := fun l hl => by
    refine ⟨64 :: 36 :: 46 :: (48 + UInt64.ofNat k) :: l, by simp, nmB_dot (fun c hc => ?_) (by simp), by simp⟩
    have hd : (48 + UInt64.ofNat k).toNat < 256 := by rw [UInt64.toNat_add]; simp; omega
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · decide
    · decide
    · decide
    · exact hd
    · rcases hl with rfl | rfl
      · simp at hc
      · simp at hc; subst hc; decide
  have k := FrO.kw
  have A := fun l hl => (((k 2 (by decide) (by decide) (by decide)).app hx.fr).app (k 9 (by decide) (by decide) (by decide))).app ((hv l hl).fr.app (k 13 (by decide) (by decide) (by decide)))
  intro r hr
  cases last
  · simpa [DotSpec.plet, DotSpec.PV] using A [] (.inl rfl) r hr
  · simpa [DotSpec.plet, DotSpec.PV] using A [36] (.inr rfl) r hr
theorem pat_tok : ∀ (f k : Nat) (xs : List (List UInt64)) {ts w r : List UInt64}, TokLO ts → DotSpec.pat f k xs ts = some (w, r) → FrO w ∧ TokLO r
  | 0, _, _, _, _, _, _, h => by simp [DotSpec.pat] at h
  | f + 1, k, xs, ts, w, r, ht, h => by
    simp only [DotSpec.pat] at h
    obtain ⟨⟨x, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hr := (splitQ ht hs).1
    dsimp only at h; split at h
    · cases h
    rename_i hc
    have hx : NamO x := splitId ht hs (Classical.byContradiction fun h => hc (.inl h))
    have hk : k ≤ 9 := by apply Classical.byContradiction; intro h; exact hc (.inr (.inl (by omega)))
    split at h
    · rename_i r1
      obtain ⟨⟨w', r2⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨i1, i2⟩ := pat_tok f _ _ (splitQ hr (by simp [splitTok] : splitTok (15 :: r1) = some ([15], r1))).1 h1
      exact ⟨(plet_fr hk _ hx).app i1, i2⟩
    · rename_i r1
      cases h
      have h1 := (splitQ hr (by simp [splitTok] : splitTok (103 :: 19 :: r) = some ([103], 19 :: r))).1
      exact ⟨plet_fr hk _ hx, (splitQ h1 (by simp [splitTok] : splitTok (19 :: r) = some ([19], r))).1⟩
    · cases h
/-- a number after a `.` becomes a name, a pattern becomes `let`s -/
theorem dig_tok : ∀ (f : Nat) {ts o : List UInt64}, TokLO ts → DotSpec.dig f ts = some o → TokLO o
  | 0, _, _, _, h => by simp [DotSpec.dig] at h
  | f + 1, ts, o, ht, h => by
    simp only [DotSpec.dig] at h
    split at h
    · cases h; exact .nil
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, hfa⟩ := splitQ ht hs
    dsimp only at h
    split at h
    · rename_i hc
      split at h
      · rename_i hb
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have hr' : TokLO (r.drop 9) := by
          obtain ⟨-, h5⟩ := hc
          cases hr with
          | @num r1 bs h8 hb' h0' =>
            have e2 : (bs ++ r1).drop 8 = r1 := List.drop_left' h8
            simpa [e2] using h0'
          | kw k h5' => injection h5 with h5; exact absurd h5 h5'
          | nil => simp at h5
          | id => simp at h5
          | pp k hk => injection h5 with h5; subst h5; rcases hk with h | h <;> exact absurd h (by decide)
          | op k _ hk => injection h5 with h5; subst h5; rcases hk with h | h <;> exact absurd h (by decide)
          | cm k l => injection h5 with h5; subst h5; exact absurd l (by decide)
          | fn k _ l => injection h5 with h5; subst h5; exact absurd l (by decide)
          | cn k _ hk => injection h5 with h5; subst h5; rcases hk with h | h <;> exact absurd h (by decide)
        have IH := dig_tok f hr' h1
        generalize r.getD 1 0 = b at hb ⊢
        have b1 := UInt64.le_iff_toNat_le.1 hb.1; have b9 := UInt64.le_iff_toNat_le.1 hb.2.1
        simp only [UInt64.reduceToNat] at b1 b9
        have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by
          simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
        have I : TokLO (14 :: 1 :: (48 + b) :: 0 :: o') := by
          simpa using TokLQ.id [48 + b] (by simp) (by rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) IH
        exact .op 55 rfl (.inr rfl) I
      · cases h
    split at h
    · rename_i hc
      obtain ⟨⟨w, r1⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have h84 : TokLO r.tail := by
        obtain ⟨-, h5⟩ := hc
        match r, h5, hr with
        | _ :: r', rfl, hr => exact (splitQ hr (by simp [splitTok] : splitTok (102 :: r') = some ([102], r'))).1
      obtain ⟨i1, i2⟩ := pat_tok _ _ _ h84 h0
      have k := FrO.kw
      have V : NamO [14, 1, 64, 1, 36, 0] := ⟨[64, 36], by simp, ⟨by decide, by decide⟩, by simp⟩
      have A := (((k 18 (by decide) (by decide) (by decide)).app V.fr).app (k 19 (by decide) (by decide) (by decide))).app i1 _ (dig_tok f i2 h1)
      simpa [DotSpec.PV] using A
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hfa _ (dig_tok f hr h1)

theorem dots_tokWF {ts o : List UInt64} (ht : TokLO ts) (h : DotSpec.dots ts = some o) : TokLO o := by
  unfold DotSpec.dots at h
  obtain ⟨ts', h0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have T := dgo_tok _ _ _ _ _ (dig_tok _ ht h0) h1
  rw [ite_eq_right (by decide)] at T
  rcases NanoMain.if_some h2 with ⟨-, h2⟩ | ⟨-, h2⟩
  · cases h2; split
    · rw [List.append_assoc]; exact OPT_tok _ (BOOL_tok _ T)
    split
    · exact BOOL_tok _ T
    · exact T
  · cases h2

/-! ### the projection stage -/
theorem pn_tok {n x : List UInt64} (hn : NamO n) (hx : NamO x) : NamO (PrjSpec.pn n x) := by
  obtain ⟨m, m1, m2, rfl⟩ := hn; obtain ⟨y, y1, y2, rfl⟩ := hx
  obtain ⟨m0, ps, h1, h2, -⟩ := TypSound.pieces_flat m
  refine ⟨64 :: m0 ++ 64 :: y, by simp, nmB_at (fun c hc => ?_) (by simp), ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | rfl | hc
    · decide
    · exact m2.1 c (h2 c hc)
    · decide
    · exact y2.1 c hc
  · unfold PrjSpec.pn PrjSpec.base
    simp only [List.cons_append, List.tail_cons, h1, List.headD_cons, List.drop_succ_cons, List.drop_zero, List.dropLast_concat]; simp
theorem aft_tok (n : List UInt64) : ∀ (f : Nat) {ts r : List UInt64}, TokLO ts → PrjSpec.aft n f ts = some r → TokLO r
  | 0, _, _, _, h => by simp [PrjSpec.aft] at h
  | f + 1, ts, r, ht, h => by
    simp only [PrjSpec.aft, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, h⟩ := h
    have hr := (splitQ ht h1).1
    split at h
    · rename_i m r2 h2
      split at h
      · cases h; split at h2
        · exact (name_tok hr h2).2
        · cases h2
      · exact aft_tok n f hr h
    · exact aft_tok n f hr h
theorem lastTy_tok : ∀ (f : Nat) {l ts a : List UInt64}, (l.head? = some 14 → NamO l) → TokLO ts → PrjSpec.lastTy f l ts = some a → a.head? = some 14 → NamO a
  | 0, _, _, _, _, _, h, _ => by simp [PrjSpec.lastTy] at h
  | f + 1, l, ts, a, hl, ht, h, h14 => by
    simp only [PrjSpec.lastTy, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨x, r, h3, h⟩ := h
    split at h
    · cases h; exact hl h14
    · exact lastTy_tok f (fun h => splitId ht h3 h) (splitQ ht h3).1 h h14
theorem guess_tok {tx r T : List UInt64} (ht : TokLO tx) (hr : TokLO r) (h : PrjSpec.guess tx r = some T) : NamO T := by
  unfold PrjSpec.guess at h
  obtain ⟨⟨n, r3⟩, g1, g2⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at g2; split at g2
  · obtain ⟨a, g3, g4⟩ := Option.bind_eq_some_iff.1 g2
    obtain ⟨r4, g5, g6⟩ := Option.bind_eq_some_iff.1 g3
    split at g4
    · rename_i h14; cases g4; exact lastTy_tok _ (by simp) (aft_tok _ _ ht g5) g6 h14
    · cases g4
  · cases g2; exact (name_tok hr g1).1
theorem pdef_fr {T x U : List UInt64} (hT : NamO T) (hx : NamO x) (hU : FrO U) : FrO (PrjSpec.pdef T x U) := by
  have hx' := hx
  obtain ⟨y, y1, y2, rfl⟩ := hx'
  have hb : ∀ c ∈ 36 :: 46 :: y, c.toNat < 256 := by
    intro c hc; simp only [List.mem_cons] at hc; rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact y2.1 c hc
  have X : NamO ([14, 1, 36, 1, 46] ++ (y.flatMap (fun c => [1, c]) ++ [0])) := ⟨36 :: 46 :: y, by simp, nmB_dot hb (by simp), by simp⟩
  have M : NamO [14, 1, 36, 0] := ⟨[36], by simp, ⟨by decide, by decide⟩, by simp⟩
  have k := FrO.kw
  have A := ((((((((k 1 (by decide) (by decide) (by decide)).app (pn_tok hT hx).fr).app (k 6 (by decide) (by decide) (by decide))).app M.fr).app (k 8 (by decide) (by decide) (by decide))).app hT.fr).app
    (((k 7 (by decide) (by decide) (by decide)).app (k 8 (by decide) (by decide) (by decide))))).app hU).app ((k 9 (by decide) (by decide) (by decide)).app X.fr)
  intro r hr; simpa [PrjSpec.pdef] using A r hr
theorem fty_tok {ts U r : List UInt64} (ht : TokLO ts) (h : PrjSpec.fty ts = some (U, r)) : TokLO r ∧ ∀ r', TokLO r' → TokLO (U ++ r') := by
  obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := splitQ ht hs
  dsimp only at h; split at h
  · obtain ⟨⟨b, r1⟩, h3, he⟩ := Option.map_eq_some_iff.1 h; cases he
    obtain ⟨h4, h5⟩ := splitQ h1 h3
    exact ⟨h4, fun r' hr => by rw [List.append_assoc]; exact h2 _ (h5 _ hr)⟩
  · cases h; exact ⟨h1, h2⟩
theorem flds_tok {T : List UInt64} (hT : NamO T) : ∀ (f : Nat) {ts : List UInt64}, TokLO ts →
    FrO (PrjSpec.flds T f ts).1 ∧ FrO (PrjSpec.flds T f ts).2.1 ∧ TokLO (PrjSpec.flds T f ts).2.2
  | 0, ts, ht => ⟨fun _ h => h, fun _ h => h, ht⟩
  | f + 1, ts, ht => by
    unfold PrjSpec.flds
    split
    · rename_i x r0 e
      obtain ⟨hx, h8⟩ := name_tok ht e
      have h8 : TokLO r0 := (splitQ h8 (by simp [splitTok] : splitTok (8 :: r0) = some ([8], r0))).1
      split
      · rename_i U r1 e1
        obtain ⟨h9, hU⟩ := fty_tok h8 e1
        have ih := flds_tok hT f h9
        generalize PrjSpec.flds T f r1 = q at ih ⊢
        obtain ⟨w, d, r2⟩ := q
        obtain ⟨i1, i2, i3⟩ := ih
        exact ⟨((hx.fr.app (.kw 8 (by decide) (by decide) (by decide))).app hU).app i1, (pdef_fr hT hx hU).app i2, i3⟩
      · exact ⟨fun _ h => h, fun _ h => h, ht⟩
    · exact ⟨fun _ h => h, fun _ h => h, ht⟩
theorem prjgo_tok {tx : List UInt64} (htx : TokLO tx) : ∀ (f : Nat) (ts o : List UInt64), TokLO ts → PrjSpec.go tx f ts = some o → TokLO o
  | 0, _, _, _, h => by simp [PrjSpec.go] at h
  | f + 1, ts, o, ht, h => by
    simp only [PrjSpec.go] at h
    split at h
    · cases h; exact .nil
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, hfa⟩ := splitQ ht hs
    dsimp only at h
    have k6 := FrO.kw 6 (by decide) (by decide) (by decide)
    have k7 := FrO.kw 7 (by decide) (by decide) (by decide)
    split at h
    · rename_i ha
      obtain ⟨⟨x, r1⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
      exact k7.app k7 _ (prjgo_tok htx f _ _ (name_tok (tail_dot hr ha.2) h2).2 h3)
    split at h
    · split at h
      · rename_i r1 hc
        obtain ⟨⟨x, r2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        dsimp only at h
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have kc : NamO [14, 1, 37, 1, 99, 0] := ⟨[37, 99], by simp, by decide, rfl⟩
          exact ((k6.app kc.fr).app k6) _ (prjgo_tok htx f _ _ hr h3)
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have kc : NamO [14, 1, 37, 1, 54, 0] := ⟨[37, 54], by simp, by decide, rfl⟩
          exact ((k6.app kc.fr).app k6) _ (prjgo_tok htx f _ _ hr h3)
        split at h
        · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have kc : NamO [14, 1, 37, 1, 51, 0] := ⟨[37, 51], by simp, by decide, rfl⟩
          exact ((k6.app kc.fr).app k6) _ (prjgo_tok htx f _ _ hr h3)
        obtain ⟨T, h4, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        have cl : ∀ (f : Nat) (ts r : List UInt64) (d : Nat), TokLO ts → PrjSpec.close f ts d = some r → TokLO r := by
          intro f; induction f with
          | zero => intro ts r d _ h; simp [PrjSpec.close] at h
          | succ f ih =>
            intro ts r d ht h; simp only [PrjSpec.close, Option.bind_eq_some_iff, Prod.exists] at h
            obtain ⟨a, r1, h1, h⟩ := h
            have hr := (splitQ ht h1).1
            split at h
            · exact ih _ _ _ hr h
            split at h
            · split at h
              · cases h; exact hr
              · exact ih _ _ _ hr h
            · exact ih _ _ _ hr h
        have hx := (name_tok (tail_dot (cl _ _ _ _ hr hc) rfl) h2).1
        exact ((k6.app (pn_tok (guess_tok htx hr h4) hx).fr).app k6) _ (prjgo_tok htx f _ _ hr h3)
      · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        exact k6 _ (prjgo_tok htx f _ _ hr h3)
    split at h
    · split at h
      · rename_i T r1 h2
        obtain ⟨hT, h8⟩ := name_tok hr h2
        have h8 : TokLO r1 := (splitQ h8 (by simp [splitTok] : splitTok (106 :: r1) = some ([106], r1))).1
        have F := flds_tok hT (r1.length + 1) h8
        generalize PrjSpec.flds T (r1.length + 1) r1 = q at F h
        obtain ⟨w, d, r2⟩ := q
        obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i1, i2, i3⟩ := F
        exact ((((FrO.kw TypSpec.STR (by decide) (by decide) (by decide)).app hT.fr).app (.kw 106 (by decide) (by decide) (by decide))).app i1).app i2 _ (prjgo_tok htx f _ _ i3 h3)
      · cases h
    · obtain ⟨o', h3, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hfa _ (prjgo_tok htx f _ _ hr h3)
theorem prj_tokWF {ts o : List UInt64} (ht : TokLO ts) (h : PrjSpec.prj ts = some o) : TokLO o := by
  unfold PrjSpec.prj at h
  split at h
  · cases h; exact ht
  · obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · cases h2; exact prjgo_tok ht _ _ _ ht h1
    · cases h2

def CellF (cs : List Nat) : Prop := ∀ c ∈ cs, 3 < c → FragO [UInt64.ofNat (c - 3)]
theorem cellF_cons {c : Nat} {cs : List Nat} (h : CellF cs) (hc : c ≤ 3) : CellF (c :: cs) := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · intro; omega
  · exact h x hx
theorem cellF_tail {cs : List Nat} (h : CellF cs) : CellF cs.tail := fun x hx => h x (List.mem_of_mem_tail hx)
theorem cellF_pop (s : Bool) : ∀ {cs : List Nat}, CellF cs → CellF (OpSpec.pop s cs).2
  | [], h => h
  | c :: r, h => by
    simp only [OpSpec.pop]
    split
    · exact h
    · exact cellF_pop s (fun x hx => h x (by simp [hx]))

theorem mtag_frag {m : List UInt64} {k : UInt64} (h : OpSpec.mtag m = some k) : FragO [k] ∧ UInt64.ofNat k.toNat = k := by
  unfold OpSpec.mtag at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have key : ∀ e ∈ OpSpec.methods, e.2 ≠ 5 ∧ e.2 ≠ 14 ∧ dsTag e.2.toNat = true := by decide
  obtain ⟨h1, h2, h3⟩ := key e (List.mem_of_find?_eq_some he)
  exact ⟨fun _ h => .kw _ h1 h2 h3 h, UInt64.ofNat_toNat⟩

/-- a named operator: the words written are whole tokens -/
theorem named_frag {a r w r2 : List UInt64} {c : Nat} (hr : TokLO r)
    (h : OpSpec.named a r = some (w, r2, c)) : FragO w ∧ TokLO r2 ∧ (3 < c → FragO [UInt64.ofNat (c - 3)]) := by
  unfold OpSpec.named at h
  obtain ⟨⟨m, r'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k, h2, h⟩ := Option.bind_eq_some_iff.1 h
  have hne : r ≠ [] := by rintro rfl; simp [splitTok] at h1
  obtain ⟨m', rest, hs, -, hrest, -⟩ := splitO hr hne
  rw [h1] at hs; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  obtain ⟨k1, k2⟩ := mtag_frag h2
  rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fragO_app fragO6 fragO6, hrest, fun _ => by rw [Nat.add_sub_cancel, k2]; exact k1⟩
  · cases h

/-- a one-token operand is a whole token -/
theorem cls0_frag {a : List UInt64} (ha : FragO a ∨ a = [54] ∨ a = [55]) (hc : PipeSpec.cls a = 0) : FragO a := by
  rcases ha with ha | rfl | rfl
  · exact ha
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

/-- the rewrite of `max`, `min` is whole tokens -/
theorem two_frag {r x y r2 : List UInt64} (k : UInt64) (hr : TokLO r) (h : OpSpec.two r = some (x, y, r2)) :
    FragO (OpSpec.sel k x y) ∧ TokLO r2 := by
  have cut : ∀ {r a r1 : List UInt64}, TokLO r → splitTok r = some (a, r1) →
      (FragO a ∨ a = [54] ∨ a = [55]) ∧ TokLO r1 := fun {r a r1} hr h1 => by
    have hne : r ≠ [] := by rintro rfl; simp [splitTok] at h1
    obtain ⟨m', rest, hs, -, hrest, ha⟩ := splitO hr hne
    rw [h1] at hs; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact ⟨ha, hrest⟩
  unfold OpSpec.two at h
  obtain ⟨⟨x', r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rcases NanoMain.if_some h with ⟨cx, h⟩ | ⟨-, h⟩
  case inr => cases h
  obtain ⟨⟨y', r2'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  rcases NanoMain.if_some h with ⟨cy, h⟩ | ⟨-, h⟩
  case inr => cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨ax, t1⟩ := cut hr h1
  obtain ⟨ay, t2⟩ := cut t1 h2
  have fx := cls0_frag ax cx
  have fy := cls0_frag ay cy.1
  have kw : ∀ t : UInt64, t ≠ 5 → t ≠ 14 → dsTag t.toNat = true → FragO [t] := fun t a b c _ h => TokLQ.kw t a b c h
  have f1 : FragO (if k = 48 then x' else y') := by split; exact fx; exact fy
  have f2 : FragO (if k = 48 then y' else x') := by split; exact fy; exact fx
  refine ⟨?_, t2⟩
  unfold OpSpec.sel
  have h6 : FragO [6, 32] := fragO_app (kw 6 (by decide) (by decide) (by decide)) (kw 32 (by decide) (by decide) (by decide))
  exact fragO_app (fragO_app (fragO_app (fragO_app (fragO_app (fragO_app (fragO_app (fragO_app h6 f1)
    (kw 20 (by decide) (by decide) (by decide))) f2) (kw 33 (by decide) (by decide) (by decide))) fy)
    (kw 34 (by decide) (by decide) (by decide))) fx) (kw 7 (by decide) (by decide) (by decide))

theorem ogo_frag : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (q : Nat) (o : List UInt64),
    TokLO ts → CellF cs → OpSpec.go f ts cs q = some o → FragO o
  | 0, _, _, _, _, _, _, h => by simp [OpSpec.go] at h
  | f + 1, ts, cs, q, o, ht, hc, h => by
    have h7 : FragO [7] := fun _ h => TokLQ.kw 7 (by decide) (by decide) (by decide) h
    simp only [OpSpec.go] at h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · -- an argument ended
      rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨c3, h⟩
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fragO_app h7 (ogo_frag f ts _ _ _ ht (cellF_tail hc) h1)
      rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨h3, h⟩
      · cases h
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        refine fragO_app ?_ (ogo_frag f ts _ _ _ ht (cellF_cons (cellF_tail hc) (Nat.le_refl _)) h1)
        cases cs with
        | nil => exact absurd (by decide) h3
        | cons c cs =>
          simp only [List.headD_cons] at c3 h3
          exact fragO_app (close_frag 3) (hc c (by simp) (by omega))
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨hne, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact oppop_frag _ _
      · cases h
    obtain ⟨a, rest, hs, -, hrest, ha⟩ := splitO ht hne
    simp only [hs, Option.bind_some] at h
    have IH := fun cs' q' o' => ogo_frag f rest cs' q' o' hrest
    rcases NanoMain.if_some h with ⟨hd, h⟩ | ⟨-, h⟩
    · -- a `.`
      rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      obtain ⟨⟨w, r2, c⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n1, n2, n3⟩ := named_frag (tail_dot hrest hd) h1
      refine fragO_app n1 (ogo_frag f r2 _ _ _ n2 (fun x hx => ?_) h2)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact n3
      · exact hc x hx
    -- a copied token is no operator token
    have fa : OpSpec.kind a q ≠ 4 → ¬ (OpSpec.kind a q = 1 ∨ OpSpec.kind a q = 2) → FragO a := fun h4 h12 => by
      rcases ha with ha | rfl | rfl
      · exact ha
      · exfalso; by_cases q1 : q = 1 <;> by_cases q5 : q = 5 <;> simp [OpSpec.kind, q1, q5] at h4 h12
      · exact absurd (by simp [OpSpec.kind]) h4
    have fc : PipeSpec.cls a = 0 ∨ PipeSpec.cls a = 2 → FragO a := fun hc => by
      rcases ha with ha | rfl | rfl
      · exact ha
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
    rcases NanoMain.if_some h with ⟨c, h⟩ | ⟨-, h⟩
    · split at h
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact fragO_app (fc (.inl c)) (IH _ _ _ hc h1)
      · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
        · cases h
        obtain ⟨⟨x, y, r2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h2, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨n1, n2⟩ := two_frag _ hrest h1
        exact fragO_app n1 (ogo_frag f r2 _ _ _ n2 hc h2)
    rcases NanoMain.if_some h with ⟨c, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fragO_app (fc (.inr c)) (IH _ _ _ (cellF_cons hc (by decide)) h1)
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨c4, h⟩
    · cases h
    rcases NanoMain.if_some h with ⟨c1, h⟩ | ⟨c12, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fragO_app fragO6 (IH _ _ _ (cellF_cons hc (by omega)) h1)
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    have fpa := fragO_app (oppop_frag (OpSpec.kind a q == 3) cs) (fa c4 c12)
    have hp := cellF_pop (OpSpec.kind a q == 3) hc
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact fragO_app fpa (IH _ _ _ (cellF_tail hp) h1)
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact fragO_app fpa (IH _ _ _ hp h1)

theorem noOp_frag : ∀ (f : Nat) (ts p : List UInt64), TokLO ts → OpSpec.noOp f ts p = true → FragO ts
  | 0, _, _, _, h => by simp [OpSpec.noOp] at h
  | _ + 1, [], _, _, _ => fragO_nil
  | f + 1, k :: ts, p, ht, h => by
    obtain ⟨a, rest, hs, e, hrest, ha⟩ := splitO ht (by simp)
    simp only [OpSpec.noOp, hs, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rw [e]
    rcases ha with ha | ha | ha
    · exact fragO_app ha (noOp_frag f rest a hrest h.2)
    · exact absurd ha h.1.1.1.1
    · exact absurd ha h.1.1.1.2

/-- the operator pass removes the operator tokens -/
theorem ops_tokWF {ts o : List UInt64} (ht : TokLO ts) (h : OpSpec.ops ts = some o) : TokLG o := by
  have fin : FragO o → TokLG o := fun ho => by simpa using ho [] .nil
  unfold OpSpec.ops at h
  split at h
  · rename_i hn; cases h; exact fin (noOp_frag _ _ _ ht hn)
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact fin (ogo_frag _ _ _ _ _ ht (by simp [CellF]) hx)
    · cases h

/-! ### the definition forms (`FunSpec.fnDs`) remove the `fun` tokens -/

section
open FunSpec

/-- a part of a token buffer without `fun` tokens -/
def FragP (a : List UInt64) : Prop := ∀ r, TokLP r → TokLP (a ++ r)
theorem fragP_nil : FragP [] := fun _ h => h
theorem fragP_app {a b : List UInt64} (ha : FragP a) (hb : FragP b) : FragP (a ++ b) := fun r h => by
  rw [List.append_assoc]; exact ha _ (hb _ h)
theorem fragP_kws : ∀ (l : List UInt64), (∀ k ∈ l, k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true) → FragP l
  | [], _ => fragP_nil
  | k :: l, h => fun r hr =>
    have hk := h k (by simp)
    TokLQ.kw k hk.1 hk.2.1 hk.2.2 (fragP_kws l (fun x hx => h x (by simp [hx])) r hr)
theorem fragP_id (nm : List UInt64) (h : nm ≠ []) (hnb : NmB nm) : FragP (14 :: nm.flatMap (fun c => [1, c]) ++ [0]) := fun r hr => by
  simpa using TokLQ.id nm h hnb hr

/-- the first token of the frame's output: whole, or a `fun` token -/
theorem splitF {ts : List UInt64} (ht : TokLF ts) {a r : List UInt64} (h : splitTok ts = some (a, r)) :
    TokLF r ∧ (FragP a ∨ ∃ k, a = [k] ∧ 71 ≤ k ∧ k ≤ 73) := by
  cases ht with
  | nil => simp [splitTok] at h
  | @kw r' k h5 h14 hok h0 =>
    simp only [splitTok, h5, h14, ite_false] at h; cases h
    exact ⟨h0, .inl (fun _ hr => .kw k h5 h14 hok hr)⟩
  | @num r' bs h8 hb h0 =>
    have e1 : (bs ++ r').take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r').drop 8 = r' := List.drop_left' h8
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h; simp only [e1, e2] at h; cases h
    exact ⟨h0, .inl (fun _ hr => by simpa using TokLQ.num bs h8 hb hr)⟩
  | @id r' nm hn hnb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨h0, .inl (by simpa using fragP_id nm hn hnb)⟩
  | @pp r' k hk h0 =>
    have n : k ≠ 5 ∧ k ≠ 14 := by rcases hk with rfl | rfl <;> decide
    simp only [splitTok, n.1, n.2, ite_false] at h; cases h
    exact ⟨h0, .inl (fun _ hr => .pp k hk hr)⟩
  | op _ ho _ _ => cases ho
  | cn _ hc => cases hc
  | @cm r' k l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false] at h; cases h
    exact ⟨h0, .inl (fun _ hr => .cm k l u hr)⟩
  | @fn r' k _ l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false] at h; cases h
    exact ⟨h0, .inr ⟨k, rfl, l, u⟩⟩

theorem tailF {k : UInt64} {r : List UInt64} (ht : TokLF (k :: r)) (h5 : k ≠ 5) (h14 : k ≠ 14) : TokLF r :=
  (splitF ht (a := [k]) (r := r) (by simp [splitTok, h5, h14])).1

theorem isTy_ok {k : UInt64} (h : isTy k = true) : k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true := by
  simp only [isTy, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> subst h <;> decide

theorem aftF : ∀ {l : List UInt64}, TokLF l → TokLF (aft l)
  | [], h => h
  | k :: l, h => by
    unfold aft
    by_cases hk : isTy k = true
    · rw [List.dropWhile_cons_of_pos hk]
      have := isTy_ok hk
      exact aftF (tailF h this.1 this.2.1)
    · rw [List.dropWhile_cons_of_neg hk]; exact h

theorem tySegF : ∀ (l T r : List UInt64), tySeg l = some (T, r) → ∀ k ∈ T, isTy k = true
  | [], _, _, h => by simp [tySeg] at h
  | k :: l, T, r, h => by
    simp only [tySeg] at h
    split at h
    · cases h; simp
    split at h
    · rename_i hk
      obtain ⟨⟨T', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hk
      · exact tySegF l T' _ h1 x hx
    · cases h

theorem fragTy {T : List UInt64} (h : ∀ k ∈ T, isTy k = true) : FragP T := fragP_kws T fun k hk => isTy_ok (h k hk)

theorem fragRes (l : List UInt64) : FragP (res l) := by
  unfold res
  refine fragP_app (fragP_app (fragP_kws _ (by decide)) (fragTy ?_)) (fragP_kws _ (by decide))
  intro k hk
  exact List.all_eq_true.1 (List.all_takeWhile (p := isTy) (l := l)) k hk

theorem fragBndr {a T : List UInt64} (ha : FragP a) (hT : ∀ k ∈ T, isTy k = true) : FragP (bndr a T) := by
  unfold bndr
  exact fragP_app (fragP_app (fragP_app (fragP_app (fragP_kws _ (by decide)) ha) (fragP_kws _ (by decide))) (fragTy hT))
    (fragP_kws _ (by decide))

theorem fragEqns {l w : List UInt64} (h : eqns l = some w) : FragP w := by
  have f2 : FragP H2 := by simpa [H2] using fragP_id [35, 35] (by simp) (by decide)
  have f3 : FragP H3 := by simpa [H3] using fragP_id [35, 35, 35] (by simp) (by decide)
  have fm : FragP MATCH := by simpa [MATCH] using fragP_id [109, 97, 116, 99, 104] (by simp) (by decide)
  have fw : FragP WITH := by simpa [WITH] using fragP_id [119, 105, 116, 104] (by simp) (by decide)
  have f18 : FragP [18] := fragP_kws _ (by decide)
  unfold eqns at h
  obtain ⟨⟨T, t1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  have hT := tySegF _ _ _ h1
  simp only at h
  split at h
  · cases h
    exact fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragBndr f2 hT) (fragRes _)) fm) f2) fw) f18
  · rename_i T' t2 h2
    have hT' := tySegF _ _ _ h2
    split at h
    · cases h
      exact fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragBndr f2 hT)
        (fragBndr f3 hT')) (fragRes _)) fm) f2) (fragP_kws _ (by decide))) f3) fw) f18
    · cases h

theorem colonF : ∀ (f : Nat) (l U : List UInt64), TokLF l → colon f l = some U → TokLF U
  | 0, _, _, _, h => by simp [colon] at h
  | f + 1, l, U, ht, h => by
    simp only [colon] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hr := (splitF ht hs).1
    simp only at h
    split at h
    · exact colonF f r U hr h
    split at h
    · cases h; exact hr
    · cases h

/-- after a prefix of keywords -/
theorem dropKw : ∀ (T U : List UInt64), (∀ k ∈ T, k ≠ 5 ∧ k ≠ 14) → T.isPrefixOf U = true → TokLF U → TokLF (U.drop T.length)
  | [], U, _, _, h => by simpa using h
  | k :: T, [], _, h, _ => by simp at h
  | k :: T, x :: U, hk, h, ht => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    have := hk k (by simp)
    simpa using dropKw T U (fun y hy => hk y (by simp [hy])) h (tailF ht this.1 this.2)

theorem fn_tok : ∀ (f m : Nat) (ts tys e out : List UInt64), TokLF ts → TokLF e → fn f m ts tys e = some out → TokLP out
  | 0, _, _, _, _, _, _, _, h => by simp [fn] at h
  | f + 1, m, [], tys, e, out, _, _, h => by
    simp only [fn] at h; split at h
    · cases h; exact .nil
    · cases h
  | f + 1, m, x :: xs, tys, e, out, ht, hte, h => by
    simp only [fn] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, hfa⟩ := splitF ht hs
    have n0 : TokLF [] := .nil
    simp only at h
    -- a part `w` written before the rest
    have wr : ∀ {w r' : List UInt64} {m' : Nat} {tys' e' o : List UInt64}, FragP w → TokLF r' → TokLF e' →
        (fn f m' r' tys' e').map (w ++ ·) = some o → TokLP o := by
      intro w r' m' tys' e' o hw hr' he' ho
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 ho
      exact hw _ (fn_tok f m' r' tys' e' o' hr' he' h1)
    split at h
    · split at h
      · cases h
      rename_i h70
      have fa : FragP a := by
        rcases hfa with c | ⟨k, rfl, l, u⟩
        · exact c
        · exact absurd ⟨UInt64.lt_of_lt_of_le (by decide) l, UInt64.lt_of_le_of_lt u (by decide)⟩ h70
      split at h
      · have h2 : TokLF (if (aft r).head? = some 9 then (aft r).drop 2 else aft r) := by
          have h3 := aftF hr
          split
          · rename_i h9 hh
            obtain ⟨l, hl⟩ : ∃ l, aft r = 9 :: l := by
              cases hl : aft r with
              | nil => rw [hl] at hh; simp at hh
              | cons y l => rw [hl] at hh; simp at hh; exact ⟨l, by rw [hh]⟩
            have hd := h9.2
            unfold hdK at hd
            rw [hl] at h3 hd ⊢
            have h4 := tailF h3 (by decide) (by decide)
            cases l with
            | nil => cases hd
            | cons k l =>
              have hk : isFun k = true := by simpa using hd
              have n5 : k ≠ 5 := by rintro rfl; exact absurd hk (by decide)
              have n14 : k ≠ 14 := by rintro rfl; exact absurd hk (by decide)
              exact tailF h4 n5 n14
          · exact h3
        exact fn_tok f _ _ _ _ _ h2 n0 h
      · exact wr fa hr n0 h
    split at h
    · rename_i h14
      have fa : FragP a := by
        rcases hfa with c | ⟨k, rfl, l, -⟩
        · exact c
        · simp at h14; subst h14; exact absurd l (by decide)
      obtain ⟨⟨T, tys'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      have hT := tySegF _ _ _ h1
      have fb := fragBndr fa hT
      simp only at h
      split at h
      · obtain ⟨U, h2, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · rename_i hp
          have hU := colonF f r U hr h2
          have := dropKw (T ++ [7]) U (by
            intro k hk
            rcases List.mem_append.1 hk with hk | hk
            · have := isTy_ok (hT k hk); exact ⟨this.1, this.2.1⟩
            · simp at hk; subst hk; decide) hp hU
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
          exact wr fb hr this h
        · cases h
      split at h
      · split at h
        · exact wr fb (tailF hr (by decide) (by decide)) n0 h
        · exact wr fb hr n0 h
        · cases h
      · exact wr fb hr n0 h
    split at h
    · split at h
      · exact fn_tok f _ _ _ _ _ hte n0 h
      · cases h
    split at h
    · cases h
    split at h
    · exact fn_tok f _ _ _ _ _ hr n0 h
    split at h
    · split at h
      · split at h
        · rename_i h71
          have : TokLF r.tail := by
            cases r with
            | nil => exact .nil
            | cons k l =>
              have hk : isFun k = true := by simpa using h71
              have n5 : k ≠ 5 := by rintro rfl; exact absurd hk (by decide)
              have n14 : k ≠ 14 := by rintro rfl; exact absurd hk (by decide)
              exact tailF hr n5 n14
          exact fn_tok f _ _ _ _ _ this n0 h
        split at h
        · exact wr (fragRes tys) hr n0 h
        · cases h
      · cases h
    split at h
    · split at h
      · exact fn_tok f _ _ _ _ _ hr n0 h
      · obtain ⟨w, h2, h⟩ := Option.bind_eq_some_iff.1 h
        exact wr (fragEqns h2) hr n0 h
    · cases h

/-- a text whose scan finds no `fun` token has none -/
theorem chk_tok : ∀ (f : Nat) (ts : List UInt64) (z q : Nat), TokLF ts → chk f ts z q = 1 → TokLP ts ∧ q = 1
  | 0, _, _, _, _, h => by simp [chk] at h
  | f + 1, [], z, q, _, h => ⟨.nil, h⟩
  | f + 1, x :: xs, z, q, ht, h => by
    simp only [chk] at h
    split at h
    · cases h
    rename_i a r hs
    obtain ⟨hr, hfa⟩ := splitF ht hs
    split at h
    · cases h
    obtain ⟨h1, h2⟩ := chk_tok f r _ _ hr h
    split at h2
    · cases h2
    rename_i hc
    refine ⟨?_, h2⟩
    have fa : FragP a := by
      rcases hfa with c | ⟨k, rfl, l, u⟩
      · exact c
      · exact absurd (.inl ⟨UInt64.lt_of_lt_of_le (by decide) l, UInt64.lt_of_le_of_lt u (by decide)⟩) hc
    rw [splitTok_app hs]; exact fa _ h1

/-- the definition-form stage's output has no `fun` token -/
theorem fnDs_tokWF {ts o : List UInt64} (ht : TokLF ts) (h : fnDs ts = some o) : TokLP o := by
  unfold fnDs at h
  split at h
  · cases h
  split at h
  · rename_i h1; cases h; exact (chk_tok _ _ _ _ ht h1).1
  · obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · cases h2; exact fn_tok _ _ _ _ _ _ ht .nil h1
    · cases h2

end

/-! ### the counter stage (`ctrDs`) copies whole tokens -/

section
open FunSpec CtrSpec

/-- the first token of a buffer without `fun` tokens: a whole piece -/
theorem splitLP {ts : List UInt64} (ht : TokLP ts) {a r : List UInt64} (h : splitTok ts = some (a, r)) : TokLP r ∧ FragP a := by
  have one : ∀ {k : UInt64} {r' : List UInt64}, k ≠ 5 → k ≠ 14 → TokLP r' → FragP [k] → splitTok (k :: r') = some (a, r) → TokLP r ∧ FragP a := by
    intro k r' h5 h14 h0 hk h
    simp only [splitTok, h5, h14, ite_false] at h; cases h; exact ⟨h0, hk⟩
  cases ht with
  | nil => simp [splitTok] at h
  | @kw r' k h5 h14 hok h0 => exact one h5 h14 h0 (fun _ hr => .kw k h5 h14 hok hr) h
  | @num r' bs h8 hb h0 =>
    have e1 : (bs ++ r').take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r').drop 8 = r' := List.drop_left' h8
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h; simp only [e1, e2] at h; cases h
    exact ⟨h0, fun _ hr => by simpa using TokLQ.num bs h8 hb hr⟩
  | @id r' nm hn hnb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some] at h; cases h
    exact ⟨h0, by simpa using fragP_id nm hn hnb⟩
  | @pp r' k hk h0 => exact one (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide) h0 (fun _ hr => .pp k hk hr) h
  | @op r' k ho => cases ho
  | cn _ hc => cases hc
  | @cm r' k h1 h2 h0 =>
    exact one (by rintro rfl; exact absurd h1 (by decide)) (by rintro rfl; exact absurd h1 (by decide)) h0 (fun _ hr => .cm k h1 h2 hr) h
  | @fn r' k ho => cases ho

theorem tailLP {ts : List UInt64} {k : UInt64} (ht : TokLP ts) (hh : ts.head? = some k) (h5 : k ≠ 5) (h14 : k ≠ 14) : TokLP ts.tail := by
  cases ts with
  | nil => cases hh
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact (splitLP ht (a := [x]) (r := xs) (by simp [splitTok, h5, h14])).1

theorem upto_tok (k : UInt64) : ∀ (f : Nat) (ts : List UInt64) (d : Nat) (w r : List UInt64), TokLP ts → upto k f ts d = some (w, r) → FragP w ∧ TokLP r
  | 0, _, _, _, _, _, h => by simp [upto] at h
  | f + 1, [], d, w, r, ht, h => by simp only [upto, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fragP_nil, .nil⟩
  | f + 1, x :: xs, d, w, r, ht, h => by
    simp only [upto] at h
    obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := splitLP ht hs
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fragP_nil, ht⟩
    · obtain ⟨⟨w', r'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
      obtain ⟨g1, g2⟩ := upto_tok k f r0 _ _ _ h1 h3
      exact ⟨fragP_app h2 g1, g2⟩

theorem tyT_tok : ∀ (l T r : List UInt64), tyT l = some (T, r) → (TokLP l → TokLP r) ∧ ∀ k ∈ T, isTy k = true
  | [], _, _, h => by simp [tyT] at h
  | k :: l, T, r, h => by
    simp only [tyT] at h
    split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun ht => tailLP ht (by rw [c.1]; rfl) (by decide) (by decide), by simp⟩
    split at h
    · rename_i hk
      obtain ⟨⟨T', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨g1, g2⟩ := tyT_tok l _ _ h1
      have ok := isTy_ok hk
      refine ⟨fun ht => g1 (tailLP ht rfl ok.1 ok.2.1), ?_⟩
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact hk
      · exact g2 x hx
    · cases h

/-- an `Option` in front of a type -/
theorem unO_tok {l : List UInt64} (ht : TokLP l) : TokLP (unO l) ∧ ∃ p, FragP p ∧ l = p ++ unO l := by
  unfold unO; split
  · rename_i h
    refine ⟨tailLP ht h (by decide) (by decide), [121], fun r hr => .kw 121 (by decide) (by decide) (by decide) hr, ?_⟩
    cases l with
    | nil => cases h
    | cons a l => simp at h; subst h; rfl
  · exact ⟨ht, [], fragP_nil, rfl⟩
theorem take_app (a b : List UInt64) : (a ++ b).take ((a ++ b).length - b.length) = a := by simp
theorem tyG_tok {l T r : List UInt64} (ht : TokLP l) (h : tyG l = some (T, r)) : TokLP r ∧ FragP T := by
  obtain ⟨hu, p, hp, e⟩ := unO_tok ht
  unfold tyG at h; split at h
  · obtain ⟨⟨a, r'⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g1, g2⟩ := splitLP hu h1
    dsimp only at h; split at h
    · rename_i h7; cases h; refine ⟨tailLP g1 h7 (by decide) (by decide), ?_⟩
      rw [splitTok_app h1, ← List.append_assoc] at e; rw [e, take_app]; exact fragP_app hp g2
    · cases h
  split at h
  · rename_i h1; split at h
    · rename_i h2; cases h
      obtain ⟨r, rfl⟩ : ∃ r, l = 121 :: 3 :: 7 :: r := by
        match l, h1, h2 with
        | a :: b :: c :: r, h1, h2 => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h2; subst h1; exact ⟨r, rfl⟩
        | [], h1, _ => cases h1
        | [_], _, h2 => cases h2
        | [_, b], _, h2 => simp at h2
      have t1 := tailLP (tailLP (tailLP ht rfl (by decide) (by decide)) rfl (by decide) (by decide)) rfl (by decide) (by decide)
      exact ⟨t1, fun r hr => .kw 121 (by decide) (by decide) (by decide) (.kw 3 (by decide) (by decide) (by decide) hr)⟩
    · cases h
  · obtain ⟨g1, g2⟩ := tyT_tok _ _ _ h; exact ⟨g1 ht, fragTy g2⟩
theorem split_some {b o c : Bool} {ts : List UInt64} (ht : TokLQ b o c ts) (hne : ts ≠ []) : splitTok ts ≠ none := by
  cases ht with
  | nil => exact absurd rfl hne
  | id nm _ _ _ => simp [splitTok, identTok_flat]
  | num bs h8 _ _ => simp [splitTok, h8]
  | kw t h5 hf => simp [splitTok, h5, hf]
  | pp t hk => rcases hk with rfl | rfl <;> simp [splitTok]
  | op t _ hk => rcases hk with rfl | rfl <;> simp [splitTok]
  | cn t _ hk => rcases hk with rfl | rfl <;> simp [splitTok]
  | cm t l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp [splitTok, n5, n14]
  | fn t _ l u =>
    have n5 : t ≠ 5 := by rintro rfl; exact absurd l (by decide)
    have n14 : t ≠ 14 := by rintro rfl; exact absurd l (by decide)
    simp [splitTok, n5, n14]
theorem tyR_tok {l : List UInt64} (ht : TokLP l) : FragP (tyR l).1 := by
  obtain ⟨hu, p, hp, e⟩ := unO_tok ht
  unfold tyR; split
  · cases h : splitTok (unO l) with
    | none => rename_i h14; exact absurd h (split_some hu (by rintro e; rw [e] at h14; cases h14))
    | some ar =>
      obtain ⟨a, r⟩ := ar
      dsimp only [Option.getD_some]
      rw [splitTok_app h, ← List.append_assoc] at e; rw [e, take_app]; exact fragP_app hp (splitLP hu h).2
  · have e2 : unO l = (unO l).takeWhile isTy ++ aft (unO l) := (List.takeWhile_append_dropWhile).symm
    have e3 : l = (p ++ (unO l).takeWhile isTy) ++ aft (unO l) := by rw [List.append_assoc, ← e2]; exact e
    have hw : FragP ((unO l).takeWhile isTy) := fragTy fun k hk => List.all_eq_true.1 (List.all_takeWhile (p := isTy) (l := unO l)) k hk
    dsimp only
    generalize aft (unO l) = z at e3
    generalize (unO l).takeWhile isTy = w at e3 hw
    rw [e3, take_app]; exact fragP_app hp hw
/-- a binder's type is a piece of the text -/
theorem colon_tok : ∀ (f : Nat) {l U : List UInt64}, TokLP l → colon f l = some U → TokLP U
  | 0, _, _, _, h => by simp [colon] at h
  | f + 1, l, U, ht, h => by
    simp only [colon] at h
    obtain ⟨⟨a, r⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g1, -⟩ := splitLP ht h1
    dsimp only at h; split at h
    · exact colon_tok f g1 h
    split at h
    · cases h; exact g1
    · cases h

theorem hdr_tok (P : Option (List UInt64)) (nm : List UInt64) (hP : ∀ p, P = some p → FragP p) : ∀ (f : Nat) (ts : List UInt64) (g z : Bool)
    (w : List UInt64), TokLP ts → hdr P nm f ts g z = some w → FragP w
  | 0, _, _, _, _, _, h => by simp [hdr] at h
  | f + 1, ts, g, z, w, ht, h => by
    simp only [hdr] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := splitLP ht hs
    dsimp only at h
    have IH := hdr_tok P nm hP f
    split at h
    · split at h
      · exact IH _ _ _ _ h1 h
      split at h
      · cases h
        split
        · exact tyR_tok h1
        · exact fragP_nil
      · cases h
    split at h
    · split at h
      · obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨T, r'⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨w', h4, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fragP_app (fragP_app (tyG_tok (colon_tok _ h1 hU) h3).2 (fragP_kws _ (by decide))) (IH _ _ _ _ h1 h4)
      · rename_i p _
        obtain ⟨w', h4, rfl⟩ := Option.map_eq_some_iff.1 h
        refine fragP_app (fragP_app ?_ ?_) (IH _ _ _ _ h1 h4)
        · split
          · exact fragP_nil
          · exact fragP_kws _ (by decide)
        · split
          · exact hP p rfl
          · exact h2
    split at h
    · obtain ⟨⟨T, r'⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      exact IH _ _ _ _ (tyG_tok h1 h3).1 h
    · cases h

theorem parts_tok {f : Nat} {r : List UInt64} {q : Parts} (ht : TokLP r) (h : parts f r = some (some q)) :
    FragP q.P1 ∧ FragP q.B1 ∧ FragP q.P2 ∧ TokLP q.b2 := by
  unfold parts at h
  obtain ⟨⟨_, e⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  have t1 := (upto_tok _ _ _ _ _ _ ht h1).2
  dsimp only at h
  split at h
  · cases h
  rename_i c1
  obtain ⟨⟨m, r1⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  have t2 := (splitLP (tailLP t1 (Decidable.of_not_not c1) (by decide) (by decide)) h2).1
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨n, r2⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  have t3 := (splitLP t2 h3).1
  obtain ⟨⟨w, r3⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
  have t4 := (splitLP t3 h4).1
  dsimp only at h
  split at h
  · cases h
  rename_i c2
  have t5 := tailLP t4 (Decidable.of_not_not fun c => c2 (.inr c)) (by decide) (by decide)
  obtain ⟨⟨P1, e1⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p1, t6⟩ := upto_tok _ _ _ _ _ _ t5 h5
  dsimp only at h
  split at h
  · cases h
  rename_i c3
  have t7 := tailLP t6 (Decidable.of_not_not c3) (by decide) (by decide)
  obtain ⟨⟨B1, e2⟩, h6, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p2, t8⟩ := upto_tok _ _ _ _ _ _ t7 h6
  dsimp only at h
  split at h
  · cases h
  rename_i c4
  have t9 := tailLP t8 (Decidable.of_not_not c4) (by decide) (by decide)
  obtain ⟨⟨P2, e3⟩, h7, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p3, t10⟩ := upto_tok _ _ _ _ _ _ t9 h7
  dsimp only at h
  split at h
  · cases h
  rename_i c5
  cases h
  exact ⟨p1, p2, p3, tailLP t10 (Decidable.of_not_not fun c => c5 (.inl c)) (by decide) (by decide)⟩

theorem form_tok {tx : List UInt64} {f : Nat} {r w : List UInt64} {q : Parts} (ht : TokLP r) (h1 : FragP q.P1) (h2 : FragP q.B1) (h3 : FragP q.P2)
    (h : form tx f r q = some w) : FragP w := by
  unfold form at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨A, a1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨C1, a2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨C2, a3, rfl⟩ := Option.map_eq_some_iff.1 h
  have K : ∀ k : UInt64, k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true → FragP [k] := fun k hk => fragP_kws _ (by simpa using hk)
  have g1 := hdr_tok _ _ (by intro p hp; cases hp) _ _ _ _ _ ht a1
  have g2 := hdr_tok _ _ (by intro p hp; cases hp; exact h1) _ _ _ _ _ ht a2
  have g3 := hdr_tok _ _ (by intro p hp; cases hp; exact h3) _ _ _ _ _ ht a3
  exact fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (fragP_app (K 8 (by decide)) g1) (K 18 (by decide))) g2)
    (K 19 (by decide))) h2) (K 18 (by decide))) g3) (K 19 (by decide))

theorem ctrGo_tok {tx : List UInt64} : ∀ (f : Nat) (ts o : List UInt64), TokLP ts → CtrSpec.go tx f ts = some o → FragP o
  | 0, _, _, _, h => by simp [CtrSpec.go] at h
  | f + 1, [], o, _, h => by simp only [CtrSpec.go, Option.some.injEq] at h; subst h; exact fragP_nil
  | f + 1, x :: xs, o, ht, h => by
    simp only [CtrSpec.go] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := splitLP ht hs
    dsimp only at h
    split at h
    · obtain ⟨⟨nm, r1⟩, hs2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨h3, h4⟩ := splitLP h1 hs2
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      cases q with
      | none =>
        obtain ⟨o', h5, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fragP_app (fragP_app h2 h4) (ctrGo_tok f _ _ h3 h5)
      | some q =>
        obtain ⟨p1, p2, p3, p4⟩ := parts_tok h3 hq
        obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h5, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fragP_app (fragP_app (fragP_app h2 h4) (form_tok h3 p1 p2 p3 hw)) (ctrGo_tok f _ _ p4 h5)
    · obtain ⟨o', h5, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fragP_app h2 (ctrGo_tok f _ _ h1 h5)

theorem ctrDs_tokWF {ts o : List UInt64} (ht : TokLP ts) (h : ctrDs ts = some o) : TokLP o := by
  unfold ctrDs at h
  split at h
  · cases h; exact ht
  · obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · cases h2; have := ctrGo_tok _ _ _ ht h1 [] .nil; simpa using this
    · cases h2

end

/-! ### the pipeline pass (`PipeSpec.pipe`) removes the pipeline tokens -/

/-- a piece of token words with condition tokens: put in front of such a buffer (`TokC`), it stays one.  The pipeline
pass copies the condition tokens (60-66), which `cmpDs` removes after it -/
def FragC (a : List UInt64) : Prop := ∀ r, TokC r → TokC (a ++ r)
theorem fragC_nil : FragC [] := fun _ h => h
theorem fragC_app {a b : List UInt64} (ha : FragC a) (hb : FragC b) : FragC (a ++ b) := fun r h => by
  simpa using ha _ (hb r h)
theorem fragC_kw (k : UInt64) (h5 : k ≠ 5) (h14 : k ≠ 14) (hok : dsTag k.toNat = true) : FragC [k] :=
  fun _ h => TokCM.kw k h5 h14 hok h
theorem fragC_cm (k : UInt64) (l : 60 ≤ k) (u : NanoMain.CmU k) : FragC [k] := fun _ h => TokCM.cm k l (u.imp id fun u => ⟨rfl, u⟩) h
theorem fragC6 : FragC [6] := fragC_kw 6 (by decide) (by decide) (by decide)
theorem fragC7 : FragC [7] := fragC_kw 7 (by decide) (by decide) (by decide)
theorem fragC_rep : ∀ (n : Nat), FragC (List.replicate n 7)
  | 0 => fragC_nil
  | n + 1 => by have := fragC_app fragC7 (fragC_rep n); simpa [List.replicate_succ] using this

/-- the first token of a `TokLP` buffer: a whole token or a condition token (`FragC`), or a pipeline token -/
theorem splitP {ts : List UInt64} (ht : TokLP ts) (hne : ts ≠ []) :
    ∃ a rest, splitTok ts = some (a, rest) ∧ ts = a ++ rest ∧ TokLP rest ∧ (FragC a ∨ a = [52] ∨ a = [53]) := by
  cases ht with
  | nil => exact absurd rfl hne
  | @kw r k h5 h14 hok h0 =>
    exact ⟨[k], r, by simp [splitTok, h5, h14], rfl, h0, .inl (fragC_kw k h5 h14 hok)⟩
  | @num r bs h8 hb h0 =>
    have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    refine ⟨5 :: bs, r, ?_, by simp, h0, .inl (fun r' hr => by simpa using TokCM.num bs h8 hb hr)⟩
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega)]; simp only [e1, e2]
  | @id r nm hn hnb h0 =>
    refine ⟨14 :: nm.flatMap (fun c => [1, c]) ++ [0], r, ?_, by simp, h0,
      .inl (fun r' hr => by simpa using TokCM.id nm hn hnb hr)⟩
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some]
  | @pp r k hk h0 =>
    rcases hk with rfl | rfl
    · exact ⟨[52], r, by simp [splitTok], rfl, h0, .inr (.inl rfl)⟩
    · exact ⟨[53], r, by simp [splitTok], rfl, h0, .inr (.inr rfl)⟩
  | op _ ho _ _ => cases ho
  | cn _ hc => cases hc
  | @cm r k l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    exact ⟨[k], r, by simp [splitTok, n5, n14], rfl, h0, .inl (fragC_cm k l u)⟩
  | @fn r k hb => cases hb

/-- the parts of a frame are whole tokens -/
abbrev FrOK (r : PipeSpec.Fr) : Prop := FragC r.pre ∧ FragC r.e ∧ FragC r.g

theorem fin_frag {r : PipeSpec.Fr} (hr : FrOK r) {x : List UInt64} (h : PipeSpec.fin r = some x) : FragC x := by
  obtain ⟨-, he, hg⟩ := hr
  unfold PipeSpec.fin at h
  split at h
  · cases h; exact fragC_app (fragC_app (fragC_app hg fragC6) he) fragC7
  split at h
  · cases h
  split at h
  · cases h; exact fragC_app (fragC_app he hg) (fragC_rep _)
  · cases h

theorem pgo_frag : ∀ (f : Nat) (ts : List UInt64) (r : PipeSpec.Fr) (ps : List PipeSpec.Fr) (o : List UInt64),
    TokLP ts → PipeSpec.go f ts r ps = some o → FrOK r → (∀ p ∈ ps, FrOK p) → FragC o
  | 0, _, _, _, _, _, h, _, _ => by simp [PipeSpec.go] at h
  | f + 1, [], r, ps, o, _, h, hr, _ => by
    simp only [PipeSpec.go] at h
    split at h
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fragC_app hr.1 (fin_frag hr hx)
    · cases h
  | f + 1, k :: ts, r, ps, o, ht, h, hr, hps => by
    obtain ⟨a, rest, hs, -, hrest, ha⟩ := splitP ht (by simp)
    simp only [PipeSpec.go, hs, Option.bind_some] at h
    have IH := fun r' ps' => pgo_frag f rest r' ps' o hrest
    obtain ⟨hpre, he, hg⟩ := hr
    have fa : PipeSpec.cls a ≠ 4 → PipeSpec.cls a ≠ 5 → FragC a := fun h4 h5 => by
      rcases ha with ha | rfl | rfl
      · exact ha
      · exact absurd (by decide) h4
      · exact absurd (by decide) h5
    generalize PipeSpec.cls a = K at h fa
    by_cases k0 : K = 0
    · rw [ite_eq_left k0] at h
      exact IH _ _ h ⟨hpre, he, fragC_app hg (fa (by omega) (by omega))⟩ hps
    rw [ite_eq_right k0] at h
    by_cases k1 : K = 1
    · rw [ite_eq_left k1] at h
      split at h
      · cases h
      · exact IH _ _ h ⟨hpre, he, fragC_app hg (fa (by omega) (by omega))⟩ hps
    rw [ite_eq_right k1] at h
    by_cases k2 : K = 2
    · rw [ite_eq_left k2] at h
      exact IH _ _ h ⟨fragC_nil, fragC_nil, fragC_nil⟩ (fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hpre, he, fragC_app hg fragC6⟩
        · exact hps p hp)
    rw [ite_eq_right k2] at h
    by_cases k3 : K = 3
    · rw [ite_eq_left k3] at h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
        simp only at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨p1, p2, p3⟩ := hps p (by simp)
        exact IH _ _ h ⟨p1, p2, fragC_app p3 (fragC_app (fragC_app hpre (fin_frag ⟨hpre, he, hg⟩ hx)) fragC7)⟩
          (fun q hq => hps q (by simp [hq]))
    rw [ite_eq_right k3] at h
    by_cases k4 : K = 4
    · rw [ite_eq_left k4] at h
      split at h
      · exact IH _ _ h ⟨hpre, he, fragC_app hg fragC6⟩ hps
      · cases h
    rw [ite_eq_right k4] at h
    by_cases k5 : K = 5
    · rw [ite_eq_left k5] at h
      split at h
      · cases h
      split at h
      · exact IH _ _ h ⟨hpre, fragC_app he hg, fragC_nil⟩ hps
      split at h
      · exact IH _ _ h ⟨hpre, fragC_app (fragC_app (fragC_app hg fragC6) he) fragC7, fragC_nil⟩ hps
      · cases h
    rw [ite_eq_right k5] at h
    by_cases k6 : K = 6
    · rw [ite_eq_left k6] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      exact IH _ _ h ⟨fragC_app (fragC_app hpre (fin_frag ⟨hpre, he, hg⟩ hx)) (fa (by omega) (by omega)), fragC_nil,
        fragC_nil⟩ hps
    rw [ite_eq_right k6] at h
    split at h
    · cases h
    split at h
    · exact IH _ _ h ⟨fragC_app (fragC_app hpre (fragC_app he hg)) (fa (by omega) (by omega)), fragC_nil, fragC_nil⟩ hps
    · exact IH _ _ h ⟨hpre, he, fragC_app hg (fa (by omega) (by omega))⟩ hps

theorem noPipe_frag : ∀ (f : Nat) (ts : List UInt64), TokLP ts → PipeSpec.noPipe f ts = true → FragC ts
  | 0, _, _, h => by simp [PipeSpec.noPipe] at h
  | _ + 1, [], _, _ => fragC_nil
  | f + 1, k :: ts, ht, h => by
    obtain ⟨a, rest, hs, e, hrest, ha⟩ := splitP ht (by simp)
    simp only [PipeSpec.noPipe, hs] at h
    have h' : (a ≠ [52] ∧ a ≠ [53]) ∧ PipeSpec.noPipe f rest = true := by simpa using h
    rw [e]
    rcases ha with ha | ha | ha
    · exact fragC_app ha (noPipe_frag f rest hrest h'.2)
    · exact absurd ha h'.1.1
    · exact absurd ha h'.1.2

/-- the pipeline pass removes the pipeline tokens: its output is a token buffer with condition tokens (`cmpDs`'s input) -/
theorem pipe_tokWF {ts o : List UInt64} (ht : TokLP ts) (h : PipeSpec.pipe ts = some o) : TokC o := by
  have fin : FragC o → TokC o := fun ho => by simpa using ho [] .nil
  unfold PipeSpec.pipe at h
  split at h
  · rename_i hn; cases h; exact fin (noPipe_frag _ _ ht hn)
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact fin (pgo_frag _ _ _ _ _ ht hx ⟨fragC_nil, fragC_nil, fragC_nil⟩ (fun p hp => by simp at hp))
    · cases h

/-- `$$…` is no prelude word -/
theorem rep_pre (j : Nat) : List.replicate (j + 2) (36 : UInt64) ∉ preW.map (·.map UInt8.toUInt64) := fun h =>
  absurd (List.mem_replicate.2 ⟨by omega, rfl⟩ : (36 : UInt64) ∈ List.replicate (j + 2) 36)
    ((by decide : ∀ p ∈ preW.map (·.map UInt8.toUInt64), (36 : UInt64) ∉ p) _ h)

theorem dollars_flat : ∀ (j : Nat) (r : List UInt64),
    dollars j ++ r = (List.replicate j (36 : UInt64)).flatMap (fun c => [1, c]) ++ 0 :: r
  | 0, r => rfl
  | j + 1, r => by simp [dollars, List.replicate_succ, dollars_flat j r]

theorem frag_wname (j : Nat) : Frag (wname j) := fun r toks h => by
  have := TokT.id (List.replicate (j + 2) (36 : UInt64)) (by simp) ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; decide, rep_pre j⟩ h
  exact ⟨_, by rw [wname, List.cons_append, dollars_flat]; exact this⟩

/-- the words `wild` writes are a well-formed token buffer -/
theorem wild_tok : ∀ (f : Nat) (ts : List UInt64) (p : Bool) (j : Nat) (out : List UInt64) (toks : List Tok),
    TokT ts toks → wild f ts p j = some out → ∃ toks', TokT out toks'
  | 0, _, _, _, _, _, _, h => by simp [wild] at h
  | f + 1, [], p, j, out, _, _, h => by simp only [wild] at h; cases h; exact ⟨[], .nil⟩
  | f + 1, x :: xs, p, j, out, toks, ht, h => by
    simp only [wild] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    have step : ∀ (pre : List UInt64) (p' : Bool) (j' : Nat) (o' : List UInt64), wild f r p' j' = some o' →
        Frag pre → ∃ toks', TokT (pre ++ o') toks' := by
      intro pre p' j' o' h1 h2
      obtain ⟨t1, h3⟩ := wild_tok f r p' j' o' tr hr h1
      exact h2 _ _ h3
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact step [18] true 0 o' h1 (fk [18] (by decide))
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact step [19] false 0 o' h1 (fk [19] (by decide))
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact step (wname j) true (j + 1) o' h1 (frag_wname j)
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact step a p j o' h1 fa

theorem dsW_tokWF {ts ts' : List UInt64} (ht : TokTW ts) (hl : ts.length < 2 ^ 24) (h : dsW ts = some ts') :
    TokTW ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨toks, ht⟩ := ht
  unfold dsW at h
  split at h
  · cases h; exact ⟨⟨toks, ht⟩, hl⟩
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · cases h2; exact ⟨wild_tok _ _ _ _ _ _ ht h1, by assumption⟩
  · cases h2

/-- the tokens `seg` cuts off are whole tokens, and so is the rest -/
theorem seg_frag : ∀ (f : Nat) (ts s r : List UInt64) (toks : List Tok), TokT ts toks → seg f ts = some (s, r) →
    Frag s ∧ ∃ toks', TokT r toks'
  | 0, _, _, _, _, _, h => by simp [seg] at h
  | f + 1, [], s, r, toks, ht, h => by
    simp only [seg, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨frag_nil, _, ht⟩
  | f + 1, x :: xs, s, r, toks, ht, h => by
    simp only [seg] at h
    obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨frag_nil, _, ht⟩
    · obtain ⟨⟨s', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨fs, tr', hr'⟩ := seg_frag f r0 s' r' tr hr h1
      exact ⟨frag_app fa fs, tr', hr'⟩

/-- the words `swap` writes are a well-formed token buffer -/
theorem swap_tok : ∀ (f : Nat) (ts : List UInt64) (a : Bool) (out : List UInt64) (toks : List Tok),
    TokT ts toks → swap f ts a = some out → ∃ toks', TokT out toks'
  | 0, _, _, _, _, _, h => by simp [swap] at h
  | f + 1, [], a, out, _, _, h => by simp only [swap] at h; cases h; exact ⟨[], .nil⟩
  | f + 1, x :: xs, a, out, toks, ht, h => by
    simp only [swap] at h
    obtain ⟨⟨y, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    split at h
    · split at h
      · obtain ⟨⟨s1, r1⟩, q1, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · rename_i r2
          obtain ⟨⟨s2, r3⟩, q2, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨o', q3, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨f1, t1, hr1⟩ := seg_frag f r s1 _ tr hr q1
          obtain ⟨t2, hr2⟩ := tokL_tail hr1 (by decide) (by decide)
          obtain ⟨f2, t3, hr3⟩ := seg_frag f r2 s2 r3 t2 hr2 q2
          obtain ⟨t4, h4⟩ := swap_tok f r3 false o' t3 hr3 q3
          have := frag_app (frag_app (frag_app (fk [18] (by decide)) f2) (fk [18] (by decide))) f1 _ _ h4
          simpa using this
        · cases h
      · obtain ⟨o', q3, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨t4, h4⟩ := swap_tok f r false o' tr hr q3
        exact fk [18] (by decide) _ _ h4
    · obtain ⟨o', q3, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t4, h4⟩ := swap_tok f r _ o' tr hr q3
      exact fa _ _ h4

theorem dsS_tokWF {ts ts' : List UInt64} (ht : TokTW ts) (h : dsS ts = some ts') : TokTW ts' := by
  obtain ⟨toks, ht⟩ := ht
  unfold dsS at h
  split at h
  · cases h; exact ⟨toks, ht⟩
  · exact swap_tok _ _ _ _ _ ht h


/-! ### the condition stage keeps whole tokens -/

/-- a word list of keyword tokens and numerals -/
def emOk : List UInt64 → Bool
  | [] => true
  | k :: r =>
    if k = 5 then
      match r with
      | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: r' =>
        [b1, b2, b3, b4, b5, b6, b7, b8].all (fun b => decide (b.toNat < 256)) && emOk r'
      | _ => false
    else (k != 14) && dsTag k.toNat && emOk r

theorem emF : ∀ (w : List UInt64), emOk w = true → Frag w
  | [], _ => frag_nil
  | k :: r, h => by
    unfold emOk at h
    by_cases k5 : k = 5
    · rw [ite_eq_left k5] at h
      subst k5
      match r, h with
      | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: r', h =>
        simp only [Bool.and_eq_true] at h
        have hb : ∀ b ∈ [b1, b2, b3, b4, b5, b6, b7, b8], b.toNat < 256 := by
          intro b hb; have := List.all_eq_true.1 h.1 b hb; simpa using this
        have := frag_app (fun r0 toks hr => ⟨_, TokT.num [b1, b2, b3, b4, b5, b6, b7, b8] rfl hb hr⟩) (emF r' h.2)
        simpa using this
    · rw [ite_eq_right k5] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have := frag_app (frag_kw k k5 h.1.1 h.1.2) (emF r h.2)
      simpa using this

/-- the first token of a `TokC` buffer: a whole token or a condition token; the rest is `TokC` -/
theorem split_fragC {p : Bool} {ts : List UInt64} (ht : TokCM p ts) {a r : List UInt64} (h : splitTok ts = some (a, r)) :
    TokCM p r ∧ (Frag a ∨ ∃ k, a = [k] ∧ 60 ≤ k ∧ (k ≤ 66 ∨ p = true ∧ 77 ≤ k ∧ k ≤ 83)) := by
  cases ht with
  | nil => simp [splitTok] at h
  | @kw r0 k h5 h14 hok h0 =>
    simp only [splitTok, h5, h14, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h0, .inl (frag_kw k h5 h14 hok)⟩
  | @num r0 bs h8 hb h0 =>
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e1 : (bs ++ r0).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r0).drop 8 = r0 := List.drop_left' h8
    rw [e1, e2]
    exact ⟨h0, .inl fun r toks hr => ⟨_, by simpa using TokT.num bs h8 hb hr⟩⟩
  | @id r0 nm hne hnb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h0, .inl fun r toks hr => ⟨_, by simpa using TokT.id nm hne hnb hr⟩⟩
  | @cm r0 k l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h0, .inr ⟨k, rfl, l, u⟩⟩

theorem fa_new {a : List UInt64} (h : Frag a ∨ ∃ k, a = [k] ∧ 60 ≤ k ∧ k ≤ 66) (hn : ¬ isNew a = true) : Frag a := by
  rcases h with h | ⟨k, rfl, l, u⟩
  · exact h
  · by_cases e : k = 60
    · subst e; exact emF [60] (by decide)
    · have l2 : 61 ≤ k := by
        rw [UInt64.le_iff_toNat_le] at l ⊢
        have : k.toNat ≠ 60 := fun h => e (UInt64.toNat_inj.1 h)
        simp only [UInt64.reduceToNat] at l ⊢; omega
      exact absurd (by simp [isNew, l2, u]) hn

theorem fa_opnd {a : List UInt64} (h : Frag a ∨ ∃ k, a = [k] ∧ 60 ≤ k ∧ k ≤ 66) (hn : isOpnd a = true) : Frag a := by
  rcases h with h | ⟨k, rfl, l, u⟩
  · exact h
  · exfalso
    have l' := UInt64.le_iff_toNat_le.1 l
    have u' := UInt64.le_iff_toNat_le.1 u
    simp only [isOpnd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat] at hn l' u'
    have e : ∀ c : UInt64, k = c → k.toNat = c.toNat := fun c e => by rw [e]
    rcases hn with ((((h | h) | h) | h) | h) | h
    · have := e _ h; simp at this; omega
    · have := e _ h; simp at this; omega
    · omega
    · have := e _ h; simp at this; omega
    · omega
    · omega

theorem popD_frag : ∀ cs : List Nat, Frag (popD cs).1
  | [] => frag_nil
  | c :: r => by
    unfold popD
    split
    · exact frag_app (emF ([34] ++ ZERO ++ [7]) (by decide)) (popD_frag r)
    split
    · exact frag_app (emF [7] (by decide)) (popD_frag r)
    · exact frag_nil

theorem popO_frag : ∀ cs : List Nat, Frag (popO cs).1
  | [] => frag_nil
  | c :: r => by
    unfold popO
    split
    · exact frag_app (emF [7] (by decide)) (popO_frag r)
    · exact frag_nil

theorem lvlEnd_frag {a w : List UInt64} {cs cs' : List Nat} (h : lvlEnd a cs = some (w, cs')) : Frag w := by
  unfold lvlEnd at h
  split at h
  · split at h
    · cases h; exact emF _ (by decide)
    split at h
    · cases h; split
      · exact emF _ (by decide)
      · exact emF _ (by decide)
    · cases h
  · cases h

theorem chainEnd_frag {a w : List UInt64} {cs cs' : List Nat} (h : chainEnd a cs = some (w, cs')) : Frag w := by
  unfold chainEnd at h
  split at h
  · split at h
    · cases h
      exact frag_app (frag_app (frag_app (frag_app (emF _ (by decide)) (popD_frag cs)) (emF _ (by decide)))
        (emF _ (by decide))) (emF _ (by decide))
    · obtain ⟨⟨w', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      exact frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (emF _ (by decide)) (popD_frag cs))
        (emF _ (by decide))) (emF _ (by decide))) (emF _ (by decide))) (emF _ (by decide))) (popO_frag _)) (lvlEnd_frag h1)
  · split at h
    · cases h
    · obtain ⟨⟨w', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      exact frag_app (frag_app (emF _ (by decide)) (popD_frag cs)) (lvlEnd_frag h1)

theorem map_someF {g : List UInt64 → List UInt64} {X : Option (List UInt64)} {out : List UInt64}
    (h : X.map g = some out) : ∃ o', X = some o' ∧ out = g o' := by
  obtain ⟨o', h1, h2⟩ := Option.map_eq_some_iff.1 h; exact ⟨o', h1, h2.symm⟩

set_option hygiene false in
/-- a piece the rewrite emits is whole tokens -/
syntax "frag_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| frag_tac) => `(tactic| first
      | exact IHo
      | exact fa_new fa0 (by assumption)
      | exact fa_opnd fa0 (by assumption)
      | exact emF _ (by decide)
      | exact chainEnd_frag hc
      | (apply frag_app <;> frag_tac)
      | (split <;> frag_tac)
      | (unfold cmpCore; repeat' split; all_goals frag_tac))

set_option hygiene false in
/-- one branch of `cgo_frag` -/
macro "cgo_fleaf" : tactic => `(tactic| (
    repeat' (first | (split at h) | (cases h; done))
    all_goals first
      | (cases h; done)
      | exact IH _ _ _ hr h
      | (obtain ⟨o', h1, rfl⟩ := map_someF h
         first
           | (have IHo := IH _ _ _ hr h1; (try dsimp only); frag_tac)
           | (have IHo := IH _ _ _ hts h1; (try dsimp only); frag_tac))
      | (obtain ⟨⟨w, cs'⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
         try simp only at h
         obtain ⟨o', h1, rfl⟩ := map_someF h
         have IHo := IH _ _ _ hr h1; (try dsimp only); frag_tac)))

/-- the rewrite's output is whole tokens -/
theorem cgo_frag : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (out : List UInt64), TokD ts →
    cgo f ts cs = some out → Frag out
  | 0, _, _, _, _, h => by simp [cgo] at h
  | f + 1, [], cs, out, _, h => by
    simp only [cgo] at h; split at h
    · cases h; exact frag_nil
    · cases h
  | f + 1, x :: xs, [], out, _, h => by simp [cgo] at h
  | f + 1, x :: xs, c :: rest, out, hts, h => by
    simp only [cgo] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, fa0⟩ := split_fragC hts hs
    replace fa0 : Frag a ∨ ∃ k, a = [k] ∧ 60 ≤ k ∧ k ≤ 66 := fa0.imp id fun ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2, h3.resolve_right (by simp)⟩
    have IH := fun ts' cs' out' (ht' : TokD ts') (h' : cgo f ts' cs' = some out') => cgo_frag f ts' cs' out' ht' h'
    simp only at h
    by_cases c0 : c = 0
    · rw [ite_eq_left c0] at h; cgo_fleaf
    rw [ite_eq_right c0] at h
    by_cases c12 : c = 1 ∨ c = 2
    · rw [ite_eq_left c12] at h; cgo_fleaf
    rw [ite_eq_right c12] at h
    by_cases c45 : c = 4 ∨ c = 5
    · rw [ite_eq_left c45] at h; cgo_fleaf
    rw [ite_eq_right c45] at h
    by_cases c69 : 6 ≤ c ∧ c ≤ 9
    · rw [ite_eq_left c69] at h; cgo_fleaf
    rw [ite_eq_right c69] at h
    by_cases c1011 : c = 10 ∨ c = 11
    · rw [ite_eq_left c1011] at h; cgo_fleaf
    rw [ite_eq_right c1011] at h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cgo_fleaf
    · cases h

/-- a `TokD` text with nothing to rewrite has no condition token: it is a token buffer -/
theorem noRw_tokL : ∀ (f : Nat) (ts : List UInt64), TokD ts → noRw f ts = true → ∃ toks, TokT ts toks
  | 0, _, _, h => by simp [noRw] at h
  | f + 1, ts, ht, h => by
    cases ht with
    | nil => exact ⟨[], .nil⟩
    | @kw r k h5 h14 hok h0 =>
      simp only [noRw, splitTok, h5, h14, ite_false] at h
      have : noRw f r = true := by split at h <;> simp_all
      obtain ⟨toks, h'⟩ := noRw_tokL f r h0 this
      exact ⟨_, .kw k h5 h14 hok h'⟩
    | @num r bs h8 hb h0 =>
      simp only [List.cons_append, noRw, splitTok, ite_true, List.length_append, h8] at h
      rw [ite_eq_left (by omega)] at h
      have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      simp only [e1, e2] at h
      have : noRw f r = true := by split at h <;> simp_all
      obtain ⟨toks, h'⟩ := noRw_tokL f r h0 this
      exact ⟨_, by simpa using TokT.num bs h8 hb h'⟩
    | @id r nm hne hnb h0 =>
      simp only [List.cons_append, noRw, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true,
        identTok_flat, Option.map_some] at h
      have : noRw f r = true := by split at h <;> simp_all
      obtain ⟨toks, h'⟩ := noRw_tokL f r h0 this
      exact ⟨_, by simpa using TokT.id nm hne hnb h'⟩
    | @cm r k l u h0 =>
      replace u := u.resolve_right (by simp)
      have l' := UInt64.le_iff_toNat_le.1 l
      simp only [UInt64.reduceToNat] at l'
      have n5 : k ≠ 5 := by intro e; subst e; simp at l'
      have n14 : k ≠ 14 := by intro e; subst e; simp at l'
      have n32 : ¬ ([k] = [32]) := by intro e; simp at e; subst e; simp at l'
      simp only [noRw, splitTok, n5, n14, ite_false, n32, Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases e : k = 60
      · obtain ⟨toks, h'⟩ := noRw_tokL f r h0 h.2
        exact ⟨_, .kw k n5 n14 (by rw [e]; decide) h'⟩
      · have l2 : 61 ≤ k := by
          rw [UInt64.le_iff_toNat_le] at l ⊢
          have : k.toNat ≠ 60 := fun h => e (UInt64.toNat_inj.1 h)
          simp only [UInt64.reduceToNat] at l ⊢; omega
        exact absurd h.1 (by simp [isNew, l2, u])

/-! ### the comparisons that are values (`ValSpec.vals`): the propositional spellings are gone -/

def FragD (a : List UInt64) : Prop := ∀ r, TokD r → TokD (a ++ r)
theorem fragD_kw (k : UInt64) (h5 : k ≠ 5) (h14 : k ≠ 14) (hok : dsTag k.toNat = true) : FragD [k] := fun _ h => TokCM.kw k h5 h14 hok h
theorem fragD_app {a b : List UInt64} (ha : FragD a) (hb : FragD b) : FragD (a ++ b) := fun r h => by
  rw [List.append_assoc]; exact ha _ (hb _ h)
theorem fragD_nil : FragD [] := fun _ h => h
theorem fragD_T : FragD ValSpec.T := fun _ h => TokCM.id [37, 46, 37, 116] (by decide) (by decide) h
theorem fragD_F : FragD ValSpec.F := fun _ h => TokCM.id [37, 46, 37, 102] (by decide) (by decide) h
theorem fragD_BOOL : FragD DotSpec.BOOL := fun _ h =>
  .kw 107 (by decide) (by decide) (by decide) (.id [37] (by decide) (by decide) (.kw 116 (by decide) (by decide) (by decide)
    (.id [37, 102] (by decide) (by decide) (.id [37, 116] (by decide) (by decide) h))))

/-- a token, with the `Bool` operator in the place of a propositional one -/
theorem old_frag {ts a r : List UInt64} (ht : TokC ts) (h : splitTok ts = some (a, r)) :
    TokC r ∧ FragD (if 77 ≤ a.headD 0 ∧ a.headD 0 ≤ 83 then [PropSpec.old (a.headD 0)] else a) := by
  cases ht with
  | nil => simp [splitTok] at h
  | @kw r0 k h5 h14 hok h0 =>
    simp only [splitTok, h5, h14, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨h0, ?_⟩
    rw [ite_eq_right (by
      rintro ⟨x, y⟩; rw [UInt64.le_iff_toNat_le] at x y; have := dsTag_le hok; simp at x y; omega)]
    exact fragD_kw k h5 h14 hok
  | @num r0 bs h8 hb h0 =>
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e1 : (bs ++ r0).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r0).drop 8 = r0 := List.drop_left' h8
    rw [e1, e2]
    exact ⟨h0, fun r hr => by simpa using TokCM.num bs h8 hb hr⟩
  | @id r0 nm hne hnb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h0, fun r hr => by simpa using TokCM.id nm hne hnb hr⟩
  | @cm r0 k l u h0 =>
    have l' := UInt64.le_iff_toNat_le.1 l
    simp only [UInt64.reduceToNat] at l'
    have n5 : k ≠ 5 := by intro e; subst e; simp at l'
    have n14 : k ≠ 14 := by intro e; subst e; simp at l'
    simp only [splitTok, n5, n14, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨h0, ?_⟩
    show FragD (if 77 ≤ k ∧ k ≤ 83 then [PropSpec.old k] else [k])
    by_cases hu : 77 ≤ k ∧ k ≤ 83
    · rw [ite_eq_left hu]; unfold PropSpec.old
      have a := UInt64.le_iff_toNat_le.1 hu.1; have b := UInt64.le_iff_toNat_le.1 hu.2
      simp only [UInt64.reduceToNat] at a b
      by_cases h83 : k = 83
      · rw [ite_eq_left h83]; exact fragD_kw 23 (by decide) (by decide) (by decide)
      · have c : k.toNat ≠ 83 := fun e => h83 (UInt64.toNat_inj.1 e)
        have hs : (k - 16).toNat = k.toNat - 16 := by
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
        rw [ite_eq_right h83, ite_eq_left (by rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; simp; omega)]
        exact fun _ h => TokCM.cm _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega) (.inl (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega)) h
    · rw [ite_eq_right hu]
      rcases u with u | ⟨-, u⟩
      · exact fun _ h => TokCM.cm k l (.inl u) h
      · exact absurd u hu

theorem vgo_tok : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (st : Nat) (o : List UInt64), TokC ts → ValSpec.go f ts cs st = some o → TokD o
  | 0, _, _, _, _, _, h => by simp [ValSpec.go] at h
  | f + 1, ts, cs, st, o, ht, h => by
    have kw := fun (t : UInt64) a b c => fragD_kw t a b c
    have k6 := kw 6 (by decide) (by decide) (by decide)
    have k7 := kw 7 (by decide) (by decide) (by decide)
    have k32 := kw 32 (by decide) (by decide) (by decide)
    have k33 := kw 33 (by decide) (by decide) (by decide)
    have k34 := kw 34 (by decide) (by decide) (by decide)
    have k115 := kw 115 (by decide) (by decide) (by decide)
    have st1 : ∀ {g : List UInt64} {ts' cs' st'}, TokC ts' → FragD g → (ValSpec.go f ts' cs' st').map (g ++ ·) = some o → TokD o := by
      intro g ts' cs' st' ht' hg h'
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact hg _ (vgo_tok f _ _ _ _ ht' h1)
    unfold ValSpec.go at h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · refine st1 ht ?_ h; split
        · exact k32
        · exact fragD_app k115 k32
    dsimp only at h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · refine st1 ht ?_ h; split
      · exact fragD_app (fragD_app (fragD_app k33 fragD_T) k34) fragD_F
      split
      · exact fragD_app k34 fragD_F
      · exact fragD_nil
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact .nil
      · cases h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hr, hf⟩ := old_frag ht hs
    dsimp only at h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · exact st1 hr k6 h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · exact st1 hr k7 h
      · cases h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · exact st1 hr k32 h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · exact st1 hr k33 h
      · cases h
    rcases NanoMain.if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · refine st1 hr ?_ h; split
      · exact fragD_app (fragD_app k33 fragD_T) k34
      · exact k33
    · exact st1 hr hf h

/-- **after the value stage no propositional spelling is left** -/
theorem vals_tokWF {ts o : List UInt64} (ht : TokC ts) (h : ValSpec.vals ts = some o) : TokD o := by
  unfold ValSpec.vals at h
  obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have T := vgo_tok _ _ _ _ _ ht h1
  rcases NanoMain.if_some h2 with ⟨-, h2⟩ | ⟨-, h2⟩
  · cases h2; split
    · exact fragD_BOOL _ T
    · exact T
  · cases h2

/-- the condition stage's output is a token buffer -/
theorem cmpDs_tok {u v : List UInt64} (hu : TokD u) (h : cmpDs u = some v) : TokTW v := by
  unfold cmpDs at h
  split at h
  · split at h
    · cases h; exact noRw_tokL _ _ hu ‹_›
    · obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      split at h2
      · cases h2; have := cgo_frag _ _ _ _ hu h1 [] [] .nil; simp only [List.append_nil] at this; exact this
      · cases h2
  · cases h

/-- the words `holes` writes are a well-formed token buffer -/
theorem holes_tok : ∀ (f : Nat) (ts : List UInt64) (p : Nat) (o : List UInt64) (toks : List Tok), TokT ts toks →
    holes f ts p = some o → ∃ toks', TokT o toks'
  | 0, _, _, _, _, _, h => by simp [holes] at h
  | f + 1, [], _, _, _, _, h => by simp only [holes] at h; cases h; exact ⟨[], .nil⟩
  | f + 1, x :: xs, p, o, toks, ht, h => by
    simp only [holes] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    split at h
    · split at h
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨t1, h3⟩ := holes_tok f r _ o' tr hr h1
        exact ⟨_, TokT.id [35] (by simp) (by decide) h3⟩
      · cases h
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t1, h3⟩ := holes_tok f r _ o' tr hr h1
      exact fa _ _ h3

theorem frag_IDN : Frag AscSpec.IDN := fun r toks h => by
  have := TokT.id [64] (by simp) (by decide) h
  exact ⟨_, by simpa [AscSpec.IDN] using this⟩

theorem frag_IDK : Frag AscSpec.IDK := fun r toks h => by
  have := TokT.id [38] (by simp) (by decide) h
  exact ⟨_, by simpa [AscSpec.IDK] using this⟩

theorem frag_IDB : Frag AscSpec.IDB := fun r toks h => by
  have := TokT.id [64, 56] (by simp) (by decide) h
  exact ⟨_, by simpa [AscSpec.IDB] using this⟩
theorem frag_IDW : Frag AscSpec.IDW := fun r toks h => by
  have := TokT.id [64, 51, 50] (by simp) (by decide) h
  exact ⟨_, by simpa [AscSpec.IDW] using this⟩


theorem frag_idDef {n : List UInt64} {k : UInt64} (hn : Frag n) (f3 : Frag [k]) :
    Frag ([1] ++ n ++ [6] ++ [14, 1, 97, 0] ++ [8] ++ [k] ++ [7] ++ [8] ++ [k] ++ [9] ++ [14, 1, 97, 0]) := by
  have fa : Frag [14, 1, 97, 0] := fun r toks h => by
    have := TokT.id [97] (by simp) (by decide) h
    exact ⟨_, by simpa using this⟩
  have f8 : Frag [8] := frag_kw 8 (by decide) (by decide) (by decide)
  exact frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app
    (fk [1] (by decide)) hn) (fk [6] (by decide))) fa) f8) f3) (fk [7] (by decide))) f8) f3) (fk [9] (by decide))) fa

theorem frag_IDDEF : Frag AscSpec.IDDEF := frag_idDef frag_IDN (frag_kw 3 (by decide) (by decide) (by decide))
theorem frag_IDDEFK : Frag AscSpec.IDDEFK := frag_idDef frag_IDK (frag_kw 35 (by decide) (by decide) (by decide))
theorem frag_IDDEFB : Frag AscSpec.IDDEFB := frag_idDef frag_IDB (frag_kw 38 (by decide) (by decide) (by decide))
theorem frag_IDDEFW : Frag AscSpec.IDDEFW := frag_idDef frag_IDW (frag_kw 135 (by decide) (by decide) (by decide))

theorem ascHead_tok {x z : UInt64} (z5 : z ≠ 5) (z14 : z ≠ 14) {r n id r2 : List UInt64} {tr : List Tok} (hr : TokT r tr)
    (hh : AscSpec.ascHead x z r = some (n, id, r2)) : Frag n ∧ Frag id ∧ ∃ t2, TokT r2 t2 := by
  unfold AscSpec.ascHead at hh
  cases hs2 : splitTok r with
  | none => rw [hs2] at hh; cases hh
  | some nr1 =>
    obtain ⟨n1, r1⟩ := nr1
    rw [hs2] at hh; simp only at hh
    obtain ⟨fn, t1, hr1⟩ := split_frag hr hs2
    have go : ∀ {k : UInt64} {d : List UInt64}, r1.take 3 = [8, k, z] → k ≠ 5 → k ≠ 14 → Frag d → some (n1, d, r1.drop 3) = some (n, id, r2) →
        Frag n ∧ Frag id ∧ ∃ t2, TokT r2 t2 := fun {k d} hc k5 k14 hd e => by
      cases e
      have e : r1 = 8 :: k :: z :: r1.drop 3 := by
        have := List.take_append_drop 3 r1; rw [hc] at this; exact this.symm
      rw [e] at hr1
      obtain ⟨t2, hr2⟩ := tokL_tail hr1 (by decide) (by decide)
      obtain ⟨t3, hr3⟩ := tokL_tail hr2 k5 k14
      exact ⟨fn, hd, tokL_tail hr3 z5 z14⟩
    split at hh
    · rename_i hc; exact go hc.2 (by decide) (by decide) frag_IDN hh
    · split at hh
      · rename_i hc; exact go hc.2 (by decide) (by decide) frag_IDB hh
      · split at hh
        · rename_i hc; exact go hc.2 (by decide) (by decide) frag_IDW hh
        · split at hh
          · rename_i hc; exact go hc.2 (by decide) (by decide) frag_IDK hh
          · cases hh

theorem asc1_tok {a r n id r2 : List UInt64} {tr : List Tok} (hr : TokT r tr) (hh : AscSpec.asc1 a r = some (n, id, r2)) :
    Frag n ∧ Frag id ∧ ∃ t2, TokT r2 t2 := by
  unfold AscSpec.asc1 at hh; split at hh
  · exact ascHead_tok (by decide) (by decide) hr hh
  · split at hh
    · exact ascHead_tok (by decide) (by decide) hr hh
    · cases hh

/-- the ascription rewrite keeps a token buffer well formed -/
theorem asc_tok : ∀ (f : Nat) (ts : List UInt64) (st : List Bool) (out : List UInt64) (toks : List Tok),
    TokT ts toks → AscSpec.asc f ts st = some out → ∃ toks', TokT out toks'
  | 0, _, _, _, _, _, h => by simp [AscSpec.asc] at h
  | f + 1, [], st, out, _, _, h => by simp only [AscSpec.asc] at h; cases h; exact ⟨[], .nil⟩
  | f + 1, x :: xs, st, out, toks, ht, h => by
    simp only [AscSpec.asc] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    have step : ∀ (pre : List UInt64) (st' : List Bool) (o' : List UInt64), AscSpec.asc f r st' = some o' →
        Frag pre → ∃ toks', TokT (pre ++ o') toks' := by
      intro pre st' o' h1 h2
      obtain ⟨t1, h3⟩ := asc_tok f r st' o' tr hr h1
      exact h2 _ _ h3
    cases hh : AscSpec.asc1 a r with
    | some nr =>
      obtain ⟨n, id, r2⟩ := nr
      rw [hh] at h; simp only at h
      obtain ⟨fn, fi, t2, h2⟩ := asc1_tok hr hh
      split at h
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨t5, h5⟩ := asc_tok f _ _ o' t2 h2 h1
        simpa using frag_app (frag_app (frag_app (frag_app (fk [2] (by decide)) fn) (fk [9] (by decide))) fi) (fk [6] (by decide)) _ _ h5
      · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨t5, h5⟩ := asc_tok f _ _ o' t2 h2 h1
        simpa using frag_app (frag_app (frag_app (fk [6] (by decide)) fi) fn) (fk [7] (by decide)) _ _ h5
    | none =>
      rw [hh] at h; simp only at h
      by_cases a2 : a = [2]
      · rw [ite_eq_left a2] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        simpa using step [2] _ o' h1 (fk [2] (by decide))
      rw [ite_eq_right a2] at h
      by_cases a13 : a = [13]
      · rw [ite_eq_left a13] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have fp : Frag ((if st.head? = some true then [7] else []) ++ [13]) := by
          refine frag_app ?_ (fk [13] (by decide))
          split
          · exact fk [7] (by decide)
          · exact frag_nil
        simpa using step _ _ o' h1 fp
      · rw [ite_eq_right a13] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact step a st o' h1 fa

theorem tokT_split {ts a r : List UInt64} (ht : TokTW ts) (h : splitTok ts = some (a, r)) : TokTW r := by
  obtain ⟨t, ht⟩ := ht
  cases ht with
  | nil => simp [splitTok] at h
  | kw k h5 h14 hk h0 => simp only [splitTok, h5, h14, ite_false] at h; cases h; exact ⟨_, h0⟩
  | @num r0 t0 bs h8 hb h0 =>
    have e2 : (bs ++ r0).drop 8 = r0 := List.drop_left' h8
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8] at h
    rw [ite_eq_left (by omega)] at h; simp only [e2] at h; cases h; exact ⟨_, h0⟩
  | id nm hn hb h0 =>
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some] at h; cases h
    exact ⟨_, h0⟩
/-- the declaration of `Option`, off and on -/
theorem OPT_off {r : List UInt64} (h : TokTW (DotSpec.OPT ++ r)) : TokTW r := by
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  have h := tokT_split h rfl
  exact h
theorem OPT_frag : Frag DotSpec.OPT := fun r toks h => by
  have kw : ∀ (k : UInt64) {r : List UInt64}, ((k != 5) && (k != 14) && dsTag k.toNat) = true → TokTW r → TokTW (k :: r) := fun k r hk ⟨_, h⟩ => by
    simp only [Bool.and_eq_true, bne_iff_ne] at hk; exact ⟨_, .kw k hk.1.1 hk.1.2 hk.2 h⟩
  have id : ∀ (nm : List UInt64) {r : List UInt64}, nm ≠ [] → NmB nm → TokTW r → TokTW (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r) := fun nm r h1 h2 ⟨_, h⟩ => ⟨_, .id nm h1 h2 h⟩
  exact kw 107 (by decide) (id [37, 111] (by decide) (by decide) (kw 106 (by decide) (id [110, 111, 110, 101] (by decide) (by decide) (id [115, 111, 109, 101] (by decide) (by decide)
    (kw 6 (by decide) (id [97] (by decide) (by decide) (id [115, 111, 109, 101, 64, 49] (by decide) (by decide) (kw 8 (by decide) (kw 3 (by decide) (kw 7 (by decide) ⟨_, h⟩))))))))))

/-- the ascription stage keeps a token buffer well formed and below 2^24 words -/
theorem dsA_tokWF {ts ts' : List UInt64} (ht : TokTW ts ∧ ts.length < 2 ^ 24) (h : AscSpec.dsA ts = some ts') :
    TokTW ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨⟨toks, ht⟩, hl⟩ := ht
  unfold AscSpec.dsA at h
  have fI : ∀ (a b c d : Bool), Frag ((if a = true then [] else AscSpec.IDDEF) ++ (if b = true then [] else AscSpec.IDDEFK) ++ (if c = true then [] else AscSpec.IDDEFB) ++ (if d = true then [] else AscSpec.IDDEFW)) := fun a b c d =>
    frag_app (frag_app (frag_app (by split; exact frag_nil; exact frag_IDDEF) (by split; exact frag_nil; exact frag_IDDEFK)) (by split; exact frag_nil; exact frag_IDDEFB)) (by split; exact frag_nil; exact frag_IDDEFW)
  simp only at h
  split at h
  · cases h; exact ⟨⟨toks, ht⟩, hl⟩
  · obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    by_cases hp : DotSpec.OPT.isPrefixOf ts = true
    · rw [ite_eq_left hp] at h1 h2
      obtain ⟨hb, h2⟩ := Option.ite_none_right_eq_some.1 h2; cases h2
      refine ⟨?_, hb⟩
      obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
      rw [List.drop_left] at h1
      obtain ⟨_, ht⟩ := OPT_off ⟨_, ht⟩
      obtain ⟨t1, h3⟩ := asc_tok _ _ _ _ _ ht h1
      rw [List.append_assoc DotSpec.OPT, List.append_assoc DotSpec.OPT, List.append_assoc DotSpec.OPT]
      exact frag_app OPT_frag (fI _ _ _ _) _ _ h3
    · rw [ite_eq_right hp] at h1 h2
      obtain ⟨hb, h2⟩ := Option.ite_none_right_eq_some.1 h2; cases h2
      refine ⟨?_, hb⟩
      obtain ⟨t1, h3⟩ := asc_tok _ _ _ _ _ ht h1
      rw [List.nil_append]
      exact fI _ _ _ _ _ _ h3

end DsSpec

namespace DsSpec
open ParSpec NanoMain

/-- a token buffer has no scope markers: the frame passes it unchanged -/
theorem frame_id {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) :
    ∀ f, ts.length < f → ∀ ph, (ph = 0 ∨ ph = 1) → ∀ st, frame f ts ph st = some ts := by
  induction ht with
  | nil => intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; simp [frame]
  | @kw r toks k h5 h14 hok _ ih =>
    intro f hf ph hph st; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hk := okTag_le k hok
    have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at hk)
    have h2 : ph ≠ 2 := by omega
    simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2, h2, ite_false, splitTok, h5, h14]
    rw [ih f (by simp at hf; omega) 1 (.inr rfl) st]; rfl
  | @num r toks bs h8 _ _ ih =>
    intro f hf ph hph st; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have h2 : ph ≠ 2 := by omega
    simp only [List.cons_append, frame, show ¬ ((5 : UInt64) = 48) by decide, show ¬ ((5 : UInt64) = 49) by decide,
      show ¬ ((5 : UInt64) = 50) by decide, show ¬ ((5 : UInt64) = 51) by decide, h2, ite_false, splitTok, ite_true,
      List.length_append, h8]
    rw [ite_eq_left (by omega)]
    have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    simp only [e1, e2]
    rw [ih f (by simp [h8] at hf; omega) 1 (.inr rfl) st]; simp
  | @id r toks nm hne _ ih =>
    intro f hf ph hph st; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have h2 : ph ≠ 2 := by omega
    simp only [List.cons_append, frame, show ¬ ((14 : UInt64) = 48) by decide, show ¬ ((14 : UInt64) = 49) by decide,
      show ¬ ((14 : UInt64) = 50) by decide, show ¬ ((14 : UInt64) = 51) by decide, h2, ite_false, splitTok,
      show ¬ ((14 : UInt64) = 5) by decide, ite_true, identTok_flat, Option.map_some]
    rw [ih f (by simp at hf; omega) 1 (.inr rfl) st]; simp

/-- a token buffer without the names `Option`, `none`, `some` has no word of the stage for dotted names and brackets -/
theorem plain_tokL {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) : ∀ f, ts.length < f → DotSpec.hasOpt f ts = false → DotSpec.plain f ts = true := by
  induction ht with
  | nil => intro f hf _; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; rfl
  | @kw r toks k h5 h14 hok h0 ih =>
    intro f hf h; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hk := okTag_le k hok
    have n : k ≠ 55 := by intro e; subst e; simp at hk
    have l : k ≤ 98 := by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
    simp only [DotSpec.hasOpt, splitTok, h5, h14, ite_false, Bool.or_eq_false_iff] at h
    simp only [DotSpec.plain, splitTok, h5, h14, ite_false, ih f (by simp at hf; omega) h.2]
    simp [n, l, h.1.1.1, h.1.1.2, h.1.2]
  | @num r toks bs h8 _ _ ih =>
    intro f hf h; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    have e3 : 8 ≤ 8 + r.length := by omega
    simp only [List.cons_append, DotSpec.hasOpt, splitTok, ite_true, List.length_append, h8, e3, e2, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, DotSpec.plain, splitTok, ite_true, List.length_append, h8, e3, e2, ih f (by simp [h8] at hf; omega) h.2]
    simp only [h.1.1.1, h.1.1.2, h.1.2, List.headD_cons]; rfl
  | @id r toks nm hne hr ih =>
    intro f hf h; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.cons_append, DotSpec.hasOpt, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, DotSpec.plain, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, ih f (by simp at hf; omega) h.2]
    simp only [h.1.1.1, h.1.1.2, h.1.2, List.headD_cons]; rfl

/-- a token buffer has no pipeline tokens -/
theorem noPipe_tokL {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) :
    ∀ f, ts.length < f → PipeSpec.noPipe f ts = true := by
  induction ht with
  | nil => intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; simp [PipeSpec.noPipe]
  | @kw r toks k h5 h14 hok _ ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hk := okTag_le k hok
    have n : k ≠ 52 ∧ k ≠ 53 := by
      refine ⟨?_, ?_⟩ <;> (intro e; subst e; simp at hk)
    simp only [PipeSpec.noPipe, splitTok, h5, h14, ite_false]
    rw [ih f (by simp at hf; omega)]; simp [n.1, n.2]
  | @num r toks bs h8 _ _ ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.cons_append, PipeSpec.noPipe, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega)]
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    simp only [e2]
    rw [ih f (by simp [h8] at hf; omega)]; simp
  | @id r toks nm hne _ ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.cons_append, PipeSpec.noPipe, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true,
      identTok_flat, Option.map_some]
    rw [ih f (by simp at hf; omega)]; simp

/-- a token buffer has none of the words from 61 on -/
theorem noHas_tokL {l u : UInt64} (hl : 61 ≤ l) {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) : ∀ f, DotSpec.has l u f ts = false := by
  have hl := UInt64.le_iff_toNat_le.1 hl
  simp only [UInt64.reduceToNat] at hl
  induction ht with
  | nil => intro f; cases f <;> simp [DotSpec.has, splitTok]
  | @kw r toks k h5 h14 hok _ ih =>
    intro f; cases f with
    | zero => rfl
    | succ f =>
      have hk := okTag_le k hok
      have : ¬ l ≤ k := fun e => by have := UInt64.le_iff_toNat_le.1 e; omega
      simp only [DotSpec.has, splitTok, h5, h14, ite_false, ih f]; simp [this]
  | @num r toks bs h8 _ _ ih =>
    intro f; cases f with
    | zero => rfl
    | succ f =>
      simp only [List.cons_append, DotSpec.has, splitTok, ite_true, List.length_append, h8]
      rw [ite_eq_left (by omega)]
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      have : ¬ l ≤ 5 := fun e => by have := UInt64.le_iff_toNat_le.1 e; simp only [UInt64.reduceToNat] at this; omega
      simp only [e2, ih f]; simp [this]
  | @id r toks nm hne _ ih =>
    intro f; cases f with
    | zero => rfl
    | succ f =>
      simp only [List.cons_append, DotSpec.has, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
        Option.map_some, ih f]
      have : ¬ l ≤ 14 := fun e => by have := UInt64.le_iff_toNat_le.1 e; simp only [UInt64.reduceToNat] at this; omega
      simp [this]

/-- the parser's words have no `.` -/
theorem noPrj_id {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) : ∀ f, ts.length < f → PrjSpec.noPrj f ts = true := by
  have h55 : ∀ {ts : List UInt64} {toks : List Tok}, TokS ts toks → (ts.head? == some 55) = false := by
    intro ts toks h; cases h with
    | nil => rfl
    | kw k _ _ hk => simp only [List.head?_cons, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; rintro rfl; exact absurd hk (by decide)
    | num => rfl
    | id => rfl
  induction ht with
  | nil => intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; rfl
  | @kw r toks k h5 h14 hk h0 ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [PrjSpec.noPrj, splitTok, h5, h14, ite_false, h55 h0, Bool.and_false, Bool.not_false, Bool.true_and]
    exact ih f (by simp at hf; omega)
  | @num r toks bs h8 _ h0 ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    simp only [List.cons_append, PrjSpec.noPrj, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega)]
    simp only [e2, h55 h0, Bool.and_false, Bool.not_false, Bool.true_and]
    exact ih f (by simp [h8] at hf; omega)
  | @id r toks nm hne h0 ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [List.cons_append, PrjSpec.noPrj, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, h55 h0, Bool.and_false, Bool.not_false, Bool.true_and]
    exact ih f (by simp at hf; omega)

/-- a token buffer has no `::` -/
theorem noCons_id {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) : ∀ f, LstSpec.has f ts = false := by
  induction ht with
  | nil => intro f; cases f <;> simp [LstSpec.has, splitTok]
  | @kw r toks k h5 h14 hk h0 ih =>
    intro f; cases f with
    | zero => rfl
    | succ f =>
      have : k ≠ 86 := by rintro rfl; exact absurd hk (by decide)
      simp [LstSpec.has, splitTok, h5, h14, LstSpec.CONS, this, ih f]
  | @num r toks bs h8 _ h0 ih =>
    intro f; cases f with
    | zero => rfl
    | succ f =>
      have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
      simp only [List.cons_append, LstSpec.has, splitTok, ite_true, List.length_append, h8]
      rw [ite_eq_left (by omega)]
      simp only [e2, ih f, Bool.or_false]; rw [Bool.eq_false_iff]; intro c; have c := eq_of_beq c; simp [LstSpec.CONS] at c
  | @id r toks nm hne h0 ih =>
    intro f; cases f with
    | zero => rfl
    | succ f =>
      simp only [List.cons_append, LstSpec.has, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, ih f, Bool.or_false]
      rw [Bool.eq_false_iff]; intro c; have c := eq_of_beq c; simp [LstSpec.CONS] at c

/-- a token buffer without operator forms, without the names `match`, `with`, without `let x := []`, with no def to rewrite and no bad
pattern (`FunSpec.chk` 1), with only plain conditions, with no step
clause first and without `_` desugars to itself (it has no pipeline tokens: `noPipe_tokL`) -/
theorem dsN_id {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) (hm : noMatch (ts.length + 1) ts = true)
    (hl : ts.length < 2 ^ 24) (hn : noNilLet (ts.length + 1) ts = true) (hc : noRw (ts.length + 1) ts = true)
    (hs : noSwap (ts.length + 1) ts false = true) (hw : noWild (ts.length + 1) ts = true) (hv : ValSpec.noVal (ts.length + 1) ts [0] 0 = true)
    (ho : OpSpec.noOp (ts.length + 1) ts [] = true) (hf : FunSpec.chk (ts.length + 1) ts 0 1 = 1) (hp : DotSpec.hasOpt (ts.length + 1) ts = false)
    (hb : BldSpec.has 0 (ts.length + 1) ts = false ∧ BldSpec.anyBare (ts.length + 1) ts = false) (hsm : SmlSpec.noSml (ts.length + 1) SmlSpec.s0 ts = true) : dsN ts = some ts := by
  have h0 : dsM ts = some ts := by
    unfold dsM; rw [frame_id ht _ (by omega) 0 (.inl rfl) [], Option.bind_some, SmlSpec.sml_id (frame_tks _ _ _ _ _ (frame_id ht _ (by omega) 0 (.inl rfl) [])) hsm, Option.bind_some]
    rw [DotSpec.dots_id (plain_tokL ht _ (by omega) hp) hl, Option.bind_some]
    unfold PrjSpec.prj; rw [ite_eq_left (noPrj_id ht _ (by omega)), Option.bind_some]
    unfold OpSpec.ops; rw [ite_eq_left ho, Option.bind_some]
    unfold LstSpec.lst; rw [ite_eq_left (noCons_id ht _), Option.bind_some]
    unfold BldSpec.elms; rw [ite_eq_left hb.1, Option.bind_some]
    unfold BldSpec.bld; rw [ite_eq_left hb, Option.bind_some]
    unfold FunSpec.fnDs; rw [ite_eq_right (by rw [hf]; decide), ite_eq_left hf, Option.bind_some]
    unfold ctrDs; rw [ite_eq_left hm, Option.bind_some]
    unfold dsQ PipeSpec.pipe; rw [noPipe_tokL ht _ (by omega), ite_eq_left rfl, Option.bind_some, ValSpec.vals_id hv hl, Option.bind_some]
    unfold cmpDs; rw [ite_eq_left hl, ite_eq_left hc, Option.bind_some]
    unfold ds0; rw [hn, ite_eq_right (by simp), ite_eq_left hl, ite_eq_left hm]
  have h1 : dsF ts = some ts := by
    unfold dsF; rw [h0, Option.bind_some]
    unfold dsS; rw [ite_eq_left hs, Option.bind_some]
    unfold dsW; rw [ite_eq_left hw]
  unfold dsN; rw [h1, Option.bind_some]; exact holes_noWild _ _ _ hw

/-- a token buffer has no propositional tokens: the pass leaves it unchanged -/
theorem props_id {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) :
    ∀ f, ts.length < f → ∀ d, PropSpec.go f ts d 0 = some ts := by
  induction ht with
  | nil => intro f hf d; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; simp [PropSpec.go]
  | @kw r toks k h5 h14 hok _ ih =>
    intro f hf d; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hk := okTag_le k hok
    have : ∃ d', PropSpec.one [k] d 0 = some ([k], d', 0) := by
      by_cases h6 : k = 6
      · subst h6; exact ⟨_, rfl⟩
      by_cases h7 : k = 7
      · subst h7; exact ⟨_, rfl⟩
      by_cases h1 : k = 1
      · subst h1; exact ⟨_, rfl⟩
      by_cases h32 : k = 32
      · subst h32; exact ⟨d, by simp [PropSpec.one]⟩
      · exact ⟨_, by rw [PropSpec.one_id (A := [k]) (k := k) rfl d 0 (by omega) (by rw [UInt64.lt_iff_toNat_lt]; simp; omega) h6 h7 h1 h32 (.inr (.inr rfl)), ite_self]⟩
    obtain ⟨d', h1⟩ := this
    simp only [PropSpec.go, splitTok, h5, h14, ite_false, Option.bind_some, h1]
    rw [ih f (by simp at hf; omega) d']; rfl
  | @num r toks bs h8 _ _ ih =>
    intro f hf d; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    simp only [List.cons_append, PropSpec.go, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega), e1, e2, Option.bind_some]
    simp only
    rw [PropSpec.one_id (k := 5) rfl d 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl), Option.bind_some, ite_self]
    simp only
    rw [ih f (by simp [h8] at hf; omega) d]; simp
  | @id r toks nm hne _ ih =>
    intro f hf d; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.cons_append, PropSpec.go, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some, Option.bind_some]
    rw [PropSpec.one_id (k := 14) rfl d 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (.inl rfl)), Option.bind_some, ite_self]
    simp only
    rw [ih f (by simp at hf; omega) d]; simp

end DsSpec
