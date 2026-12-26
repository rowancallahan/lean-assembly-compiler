/- Nano/Lexer/DsTok: the desugared words are a well-formed token buffer (`TokWF`, the parser's hypothesis),
and a token buffer without the identifier `match` desugars to itself. -/
import Nano.Lexer.WildSound
import Nano.Lexer.MainTokWF
namespace DsSpec
open ParSpec

/-- a piece of words that is a sequence of whole tokens -/
def Frag (a : List UInt64) : Prop := ∀ r toks, TokL r toks → ∃ toks', TokL (a ++ r) toks'

theorem frag_nil : Frag [] := fun _ toks h => ⟨toks, h⟩
theorem frag_app {a b : List UInt64} (ha : Frag a) (hb : Frag b) : Frag (a ++ b) := fun r toks h => by
  obtain ⟨t1, h1⟩ := hb r toks h
  obtain ⟨t2, h2⟩ := ha _ t1 h1
  exact ⟨t2, by simpa [List.append_assoc] using h2⟩
theorem frag_kw (k : UInt64) (h5 : k ≠ 5) (h14 : k ≠ 14) (hok : okTag k.toNat = true) : Frag [k] :=
  fun _ _ h => ⟨_, TokL.kw k h5 h14 hok h⟩
theorem frag_MU : Frag MU := fun r toks h => by
  have := TokL.id [36] (by simp) h
  exact ⟨_, by simpa [MU] using this⟩

theorem frag_kws : ∀ (l : List UInt64), (∀ k ∈ l, k ≠ 5 ∧ k ≠ 14 ∧ okTag k.toNat = true) → Frag l
  | [], _ => frag_nil
  | k :: l, h => by
    have := frag_app (frag_kw k (h k (by simp)).1 (h k (by simp)).2.1 (h k (by simp)).2.2)
      (frag_kws l (fun k' hk => h k' (by simp [hk])))
    simpa using this

/-- the first token of a well-formed buffer is a whole token, and the rest is well formed -/
theorem split_frag {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) {a r : List UInt64}
    (h : splitTok ts = some (a, r)) : Frag a ∧ ∃ toks', TokL r toks' := by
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
    exact ⟨fun r toks hr => ⟨_, by simpa using TokL.num bs h8 hb hr⟩, _, h0⟩
  | @id r0 toks0 nm hne h0 =>
    have hi : ∀ (m : List UInt64) (r' : List UInt64), identTok (m.flatMap (fun c => [1, c]) ++ 0 :: r') =
        some (m.flatMap (fun c => [1, c]) ++ [0], r') := by
      intro m r'; induction m with
      | nil => simp [identTok]
      | cons c m ih => simp [identTok, ih]
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, hi,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun r toks hr => ⟨_, by simpa using TokL.id nm hne hr⟩, _, h0⟩

end DsSpec

namespace DsSpec
open ParSpec

theorem tokL_tail {k : UInt64} {r : List UInt64} {toks : List Tok} (h : TokL (k :: r) toks) (h5 : k ≠ 5) (h14 : k ≠ 14) :
    ∃ toks', TokL r toks' := by
  cases h with
  | kw _ _ _ _ h0 => exact ⟨_, h0⟩
  | num => exact absurd rfl h5
  | id => exact absurd rfl h14

theorem kws_ok : ∀ k ∈ ([1, 2, 6, 7, 9, 13, 15, 18, 19, 22, 23, 27, 32, 33, 34] : List UInt64), k ≠ 5 ∧ k ≠ 14 ∧ okTag k.toNat = true := by
  decide

theorem fk (l : List UInt64) (h : ∀ k ∈ l, k ∈ ([1, 2, 6, 7, 9, 13, 15, 18, 19, 22, 23, 27, 32, 33, 34] : List UInt64)) : Frag l :=
  frag_kws l (fun k hk => kws_ok k (h k hk))

theorem fpre (b : Bool) : Frag (if b then [] else [34]) := by
  split
  · exact frag_nil
  · exact fk _ (by decide)

/-- the literals of an or-pattern are whole tokens, and so is their value `orCode` -/
theorem lits_frag : ∀ (f : Nat) (ts : List UInt64) (ws : List (List UInt64)) (r2 : List UInt64) (toks : List Tok),
    TokL ts toks → lits f ts = some (ws, r2) → Frag (orCode ws) ∧ ws ≠ [] ∧ ∃ toks', TokL r2 toks'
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
          have := frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (fk [32] (by decide)) frag_MU)
            (fk [23] (by decide))) fa) (fk [33] (by decide))) frag_MU) (frag_app (fk [34] (by decide)) g1)
          simpa [orCode] using this
      · cases h
    · rw [ite_eq_right c5] at h; cases h

theorem frag_MU2 : Frag MU2 := fun r toks h => by
  have := TokL.id [36, 36] (by simp) h
  exact ⟨_, by simpa [MU2] using this⟩

theorem frag_ZERO : Frag ZERO := fun r toks h => by
  have := TokL.num [0, 0, 0, 0, 0, 0, 0, 0] rfl (by decide) h
  exact ⟨_, by simpa [ZERO] using this⟩

theorem pat1_frag {l r : List UInt64} {p : Option (List UInt64)} {toks : List Tok} (ht : TokL l toks)
    (h : pat1 l = some (p, r)) : (∀ a, p = some a → Frag a) ∧ ∃ toks', TokL r toks' := by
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
theorem pat2_frag {r1 r2 : List UInt64} {p q : Option (List UInt64)} {toks : List Tok} (b : Bool) (ht : TokL r1 toks)
    (h : pat2 r1 = some (p, q, r2)) : Frag (armCode2 b p q).1 ∧ ∃ toks', TokL r2 toks' := by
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
      · exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32] (by decide))) frag_MU2) (fk [23] (by decide)))
          (fq y rfl)) (fk [33] (by decide))
      · exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32] (by decide))) frag_MU) (fk [23] (by decide)))
          (fp x rfl)) (fk [33] (by decide))
      · exact frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app (frag_app
          (fpre b) (fk [32, 6, 6] (by decide))) frag_MU) (fk [22] (by decide))) (fp x rfl)) (fk [7, 27, 6] (by decide)))
          frag_MU2) (fk [22] (by decide))) (fq y rfl)) (fk [7, 7, 23] (by decide))) frag_ZERO) (fk [33] (by decide))
    · cases h
  · cases h

theorem pat_frag {r1 r2 w : List UInt64} {p : Pat} {b c : Bool} {toks : List Tok} (ht : TokL r1 toks)
    (hp : pat r1 = some (p, r2)) (ha : armCode b p = some (w, c)) : Frag w ∧ ∃ toks', TokL r2 toks' := by
  unfold pat at hp
  obtain ⟨⟨a, r⟩, hs, hp⟩ := Option.bind_eq_some_iff.1 hp
  simp only at hp
  obtain ⟨fa, tr, hr⟩ := split_frag ht hs
  have one : ∀ (r' : List UInt64), r = 19 :: r' → ∃ toks', TokL r' toks' := by
    intro r' e; subst e; exact tokL_tail hr (by decide) (by decide)
  by_cases c5 : a.head? = some 5
  · rw [ite_eq_left c5] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [armCode, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      refine ⟨?_, one _ rfl⟩
      exact frag_app (frag_app (frag_app (frag_app (frag_app (fpre b) (fk [32] (by decide))) frag_MU) (fk [23] (by decide))) fa)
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

/-- the code `go` emits is a well-formed token buffer -/
theorem go_tok : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (sc : Bool) (out : List UInt64) (toks : List Tok),
    TokL ts toks → go f ts cs sc = some out → ∃ toks', TokL out toks'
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
        Frag pre → ∃ toks', TokL (pre ++ o') toks' := by
      intro pre cs' sc' o' h1 h2
      obtain ⟨t1, h3⟩ := go_tok f r cs' sc' o' tr hr h1
      exact h2 _ _ h3
    have arm : ∀ (pre r1 : List UInt64) (p : Pat) (r2 w : List UInt64) (bb c' : Bool) (cs' : List Nat) (o' : List UInt64)
        (toks1 : List Tok), TokL r1 toks1 → pat r1 = some (p, r2) → armCode bb p = some (w, c') → go f r2 cs' false = some o' →
        Frag pre → ∃ toks', TokL (pre ++ w ++ o') toks' := by
      intro pre r1 p r2 w bb c' cs' o' toks1 h0 h1 h2 h3 h4
      obtain ⟨fw, t2, hr2⟩ := pat_frag h0 h1 h2
      obtain ⟨t3, h5⟩ := go_tok f r2 cs' false o' t2 hr2 h3
      exact frag_app h4 fw _ _ h5
    have arm2 : ∀ (pre r1 : List UInt64) (p q : Option (List UInt64)) (r2 : List UInt64) (bb : Bool) (cs' : List Nat)
        (o' : List UInt64) (toks1 : List Tok), TokL r1 toks1 → pat2 r1 = some (p, q, r2) → go f r2 cs' false = some o' →
        Frag pre → ∃ toks', TokL (pre ++ (armCode2 bb p q).1 ++ o') toks' := by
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
            have := arm [13] _ p r2 w true c' _ o' _ hr1 h1 h2 h3 (fk [13] (by decide))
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

theorem ds0_tokWF {ts ts' : List UInt64} (ht : TokWF ts) (h : ds0 ts = some ts') : TokWF ts' ∧ ts'.length < 2 ^ 24 := by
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

theorem identTok_flat (m r : List UInt64) :
    identTok (m.flatMap (fun c => [1, c]) ++ 0 :: r) = some (m.flatMap (fun c => [1, c]) ++ [0], r) := by
  induction m with
  | nil => simp [identTok]
  | cons c m ih => simp [identTok, ih]

theorem okTag_le (k : UInt64) (h : okTag k.toNat = true) : k.toNat ≤ 47 := by
  unfold okTag at h; simp at h; omega

theorem split_sc (n : List UInt8) (r : List UInt64) :
    splitTok (14 :: ((n.flatMap fun b => [1, b.toUInt64]) ++ [0] ++ r)) =
      some (14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0], r) := by
  have e : (n.flatMap fun b => [1, b.toUInt64]) = (n.map UInt8.toUInt64).flatMap (fun c => [1, c]) := by
    simp [List.flatMap_map]
  rw [e]
  simp only [List.append_assoc, splitTok, show ¬ ((14 : UInt64) = 5) by decide,
    ite_false, ite_true, identTok_flat, Option.map_some, List.cons_append, List.nil_append]

/-- token words with pipeline tokens (52, 53) between whole tokens: the output of the scope frame -/
inductive TokLP : List UInt64 → Prop
  | nil : TokLP []
  | kw {r : List UInt64} (t : UInt64) : t ≠ 5 → t ≠ 14 → okTag t.toNat = true → TokLP r → TokLP (t :: r)
  | num {r : List UInt64} (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → TokLP r → TokLP (5 :: bs ++ r)
  | id {r : List UInt64} (nm : List UInt64) : nm ≠ [] → TokLP r → TokLP (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r)
  | pp {r : List UInt64} (t : UInt64) : (t = 52 ∨ t = 53) → TokLP r → TokLP (t :: r)

/-- the scope frame removes the scope markers: its output is a token buffer with pipeline tokens -/
theorem frame_tokWF {ts : List UInt64} (ht : NanoMain.TokLM ts) : ∀ f ph st b, frame f ts ph st = some b → TokLP b := by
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
      have hk := okTag_le k hok
      have n : k ≠ 48 ∧ k ≠ 49 ∧ k ≠ 50 ∧ k ≠ 51 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at hk)
      simp only [frame, n.1, n.2.1, n.2.2.1, n.2.2.2, ite_false] at h
      split at h
      · cases h
      simp only [splitTok, h5, h14, ite_false] at h
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .kw k h5 h14 hok (ih f 1 st b' h1)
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
      simpa using TokLP.num bs h8 hb (ih f 1 st b' h1)
  | @id r nm hne _ ih =>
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
      simpa using TokLP.id nm hne (ih f 1 st b' h1)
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
      exact .pp k hk (ih f 1 st b' h1)

/-! ### the pipeline pass (`PipeSpec.pipe`) removes the pipeline tokens -/

theorem frag6 : Frag [6] := frag_kw 6 (by decide) (by decide) (by decide)
theorem frag7 : Frag [7] := frag_kw 7 (by decide) (by decide) (by decide)
theorem frag_rep : ∀ (n : Nat), Frag (List.replicate n 7)
  | 0 => frag_nil
  | n + 1 => by have := frag_app frag7 (frag_rep n); simpa [List.replicate_succ] using this

/-- the first token of a `TokLP` buffer: a whole token or a pipeline token -/
theorem splitP {ts : List UInt64} (ht : TokLP ts) (hne : ts ≠ []) :
    ∃ a rest, splitTok ts = some (a, rest) ∧ ts = a ++ rest ∧ TokLP rest ∧ (Frag a ∨ a = [52] ∨ a = [53]) := by
  cases ht with
  | nil => exact absurd rfl hne
  | @kw r k h5 h14 hok h0 =>
    exact ⟨[k], r, by simp [splitTok, h5, h14], rfl, h0, .inl (frag_kw k h5 h14 hok)⟩
  | @num r bs h8 hb h0 =>
    have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    refine ⟨5 :: bs, r, ?_, by simp, h0, .inl (fun r' toks hr => ⟨_, by simpa using TokL.num bs h8 hb hr⟩)⟩
    simp only [List.cons_append, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega)]; simp only [e1, e2]
  | @id r nm hn h0 =>
    refine ⟨14 :: nm.flatMap (fun c => [1, c]) ++ [0], r, ?_, by simp, h0,
      .inl (fun r' toks hr => ⟨_, by simpa using TokL.id nm hn hr⟩)⟩
    simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat,
      Option.map_some]
  | @pp r k hk h0 =>
    rcases hk with rfl | rfl
    · exact ⟨[52], r, by simp [splitTok], rfl, h0, .inr (.inl rfl)⟩
    · exact ⟨[53], r, by simp [splitTok], rfl, h0, .inr (.inr rfl)⟩

/-- the parts of a frame are whole tokens -/
abbrev FrOK (r : PipeSpec.Fr) : Prop := Frag r.pre ∧ Frag r.e ∧ Frag r.g

theorem fin_frag {r : PipeSpec.Fr} (hr : FrOK r) {x : List UInt64} (h : PipeSpec.fin r = some x) : Frag x := by
  obtain ⟨-, he, hg⟩ := hr
  unfold PipeSpec.fin at h
  split at h
  · cases h; exact frag_app (frag_app (frag_app hg frag6) he) frag7
  split at h
  · cases h
  split at h
  · cases h; exact frag_app (frag_app he hg) (frag_rep _)
  · cases h

theorem pgo_frag : ∀ (f : Nat) (ts : List UInt64) (r : PipeSpec.Fr) (ps : List PipeSpec.Fr) (o : List UInt64),
    TokLP ts → PipeSpec.go f ts r ps = some o → FrOK r → (∀ p ∈ ps, FrOK p) → Frag o
  | 0, _, _, _, _, _, h, _, _ => by simp [PipeSpec.go] at h
  | f + 1, [], r, ps, o, _, h, hr, _ => by
    simp only [PipeSpec.go] at h
    split at h
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact frag_app hr.1 (fin_frag hr hx)
    · cases h
  | f + 1, k :: ts, r, ps, o, ht, h, hr, hps => by
    obtain ⟨a, rest, hs, -, hrest, ha⟩ := splitP ht (by simp)
    simp only [PipeSpec.go, hs, Option.bind_some] at h
    have IH := fun r' ps' => pgo_frag f rest r' ps' o hrest
    obtain ⟨hpre, he, hg⟩ := hr
    have fa : PipeSpec.cls a ≠ 4 → PipeSpec.cls a ≠ 5 → Frag a := fun h4 h5 => by
      rcases ha with ha | rfl | rfl
      · exact ha
      · exact absurd (by decide) h4
      · exact absurd (by decide) h5
    generalize PipeSpec.cls a = K at h fa
    by_cases k0 : K = 0
    · rw [ite_eq_left k0] at h
      exact IH _ _ h ⟨hpre, he, frag_app hg (fa (by omega) (by omega))⟩ hps
    rw [ite_eq_right k0] at h
    by_cases k1 : K = 1
    · rw [ite_eq_left k1] at h
      split at h
      · cases h
      · exact IH _ _ h ⟨hpre, he, frag_app hg (fa (by omega) (by omega))⟩ hps
    rw [ite_eq_right k1] at h
    by_cases k2 : K = 2
    · rw [ite_eq_left k2] at h
      exact IH _ _ h ⟨frag_nil, frag_nil, frag_nil⟩ (fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hpre, he, frag_app hg frag6⟩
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
        exact IH _ _ h ⟨p1, p2, frag_app p3 (frag_app (frag_app hpre (fin_frag ⟨hpre, he, hg⟩ hx)) frag7)⟩
          (fun q hq => hps q (by simp [hq]))
    rw [ite_eq_right k3] at h
    by_cases k4 : K = 4
    · rw [ite_eq_left k4] at h
      split at h
      · exact IH _ _ h ⟨hpre, he, frag_app hg frag6⟩ hps
      · cases h
    rw [ite_eq_right k4] at h
    by_cases k5 : K = 5
    · rw [ite_eq_left k5] at h
      split at h
      · cases h
      split at h
      · exact IH _ _ h ⟨hpre, frag_app he hg, frag_nil⟩ hps
      split at h
      · exact IH _ _ h ⟨hpre, frag_app (frag_app (frag_app hg frag6) he) frag7, frag_nil⟩ hps
      · cases h
    rw [ite_eq_right k5] at h
    by_cases k6 : K = 6
    · rw [ite_eq_left k6] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      exact IH _ _ h ⟨frag_app (frag_app hpre (fin_frag ⟨hpre, he, hg⟩ hx)) (fa (by omega) (by omega)), frag_nil,
        frag_nil⟩ hps
    rw [ite_eq_right k6] at h
    split at h
    · cases h
    split at h
    · exact IH _ _ h ⟨frag_app (frag_app hpre (frag_app he hg)) (fa (by omega) (by omega)), frag_nil, frag_nil⟩ hps
    · exact IH _ _ h ⟨hpre, he, frag_app hg (fa (by omega) (by omega))⟩ hps

theorem noPipe_frag : ∀ (f : Nat) (ts : List UInt64), TokLP ts → PipeSpec.noPipe f ts = true → Frag ts
  | 0, _, _, h => by simp [PipeSpec.noPipe] at h
  | _ + 1, [], _, _ => frag_nil
  | f + 1, k :: ts, ht, h => by
    obtain ⟨a, rest, hs, e, hrest, ha⟩ := splitP ht (by simp)
    simp only [PipeSpec.noPipe, hs] at h
    have h' : (a ≠ [52] ∧ a ≠ [53]) ∧ PipeSpec.noPipe f rest = true := by simpa using h
    rw [e]
    rcases ha with ha | ha | ha
    · exact frag_app ha (noPipe_frag f rest hrest h'.2)
    · exact absurd ha h'.1.1
    · exact absurd ha h'.1.2

/-- the pipeline pass removes the pipeline tokens: its output is a token buffer -/
theorem pipe_tokWF {ts o : List UInt64} (ht : TokLP ts) (h : PipeSpec.pipe ts = some o) : TokWF o := by
  have fin : Frag o → TokWF o := fun ho => by
    obtain ⟨toks, h'⟩ := ho [] [] .nil; exact ⟨toks, by simpa using h'⟩
  unfold PipeSpec.pipe at h
  split at h
  · rename_i hn; cases h; exact fin (noPipe_frag _ _ ht hn)
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact fin (pgo_frag _ _ _ _ _ ht hx ⟨frag_nil, frag_nil, frag_nil⟩ (fun p hp => by simp at hp))
    · cases h

theorem dollars_flat : ∀ (j : Nat) (r : List UInt64),
    dollars j ++ r = (List.replicate j (36 : UInt64)).flatMap (fun c => [1, c]) ++ 0 :: r
  | 0, r => rfl
  | j + 1, r => by simp [dollars, List.replicate_succ, dollars_flat j r]

theorem frag_wname (j : Nat) : Frag (wname j) := fun r toks h => by
  have := TokL.id (List.replicate (j + 2) (36 : UInt64)) (by simp) h
  exact ⟨_, by rw [wname, List.cons_append, dollars_flat]; exact this⟩

/-- the words `wild` writes are a well-formed token buffer -/
theorem wild_tok : ∀ (f : Nat) (ts : List UInt64) (p : Bool) (j : Nat) (out : List UInt64) (toks : List Tok),
    TokL ts toks → wild f ts p j = some out → ∃ toks', TokL out toks'
  | 0, _, _, _, _, _, _, h => by simp [wild] at h
  | f + 1, [], p, j, out, _, _, h => by simp only [wild] at h; cases h; exact ⟨[], .nil⟩
  | f + 1, x :: xs, p, j, out, toks, ht, h => by
    simp only [wild] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    obtain ⟨fa, tr, hr⟩ := split_frag ht hs
    have step : ∀ (pre : List UInt64) (p' : Bool) (j' : Nat) (o' : List UInt64), wild f r p' j' = some o' →
        Frag pre → ∃ toks', TokL (pre ++ o') toks' := by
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

theorem dsW_tokWF {ts ts' : List UInt64} (ht : TokWF ts) (hl : ts.length < 2 ^ 24) (h : dsW ts = some ts') :
    TokWF ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨toks, ht⟩ := ht
  unfold dsW at h
  split at h
  · cases h; exact ⟨⟨toks, ht⟩, hl⟩
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · cases h2; exact ⟨wild_tok _ _ _ _ _ _ ht h1, by assumption⟩
  · cases h2

/-- the tokens `seg` cuts off are whole tokens, and so is the rest -/
theorem seg_frag : ∀ (f : Nat) (ts s r : List UInt64) (toks : List Tok), TokL ts toks → seg f ts = some (s, r) →
    Frag s ∧ ∃ toks', TokL r toks'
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
    TokL ts toks → swap f ts a = some out → ∃ toks', TokL out toks'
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

theorem dsS_tokWF {ts ts' : List UInt64} (ht : TokWF ts) (h : dsS ts = some ts') : TokWF ts' := by
  obtain ⟨toks, ht⟩ := ht
  unfold dsS at h
  split at h
  · cases h; exact ⟨toks, ht⟩
  · exact swap_tok _ _ _ _ _ ht h

/-- **the desugared words are well formed** -/
theorem ds_tokWF {ts ts' : List UInt64} (ht : NanoMain.TokLM ts) (h : ds ts = some ts') :
    TokWF ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨c0, h, hk⟩ := Option.bind_eq_some_iff.1 (show (dsN ts).bind NameSpec.keep = some ts' from h)
  unfold NameSpec.keep at hk; split at hk <;> cases hk
  unfold dsN at h
  obtain ⟨m', hm', h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.1 hm'
  unfold dsM at hm
  obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 hm
  obtain ⟨c, hc, h3⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨w, l⟩ := ds0_tokWF (pipe_tokWF (frame_tokWF ht _ _ _ _ hb) hc) h3
  exact dsW_tokWF (dsS_tokWF w hs) (by rw [dsS_len hs]; exact l) h1

end DsSpec

namespace DsSpec
open ParSpec

theorem flat0_inj : ∀ (a b : List UInt64), a.flatMap (fun c => [1, c]) ++ [0] = b.flatMap (fun c => [1, c]) ++ [0] → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    rw [flat0_inj a b (by simpa using h)]

/-- the name `match` as a token -/
def matchTok : Tok := .id [109, 97, 116, 99, 104]

theorem noMatch_tok {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) (hm : matchTok ∉ toks) :
    ∀ f, ts.length < f → noMatch f ts = true := by
  induction ht with
  | nil => intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; simp [noMatch]
  | @kw r toks k h5 h14 _ _ ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [noMatch, splitTok, h5, h14, ite_false]
    rw [ih (fun e => hm (List.mem_cons_of_mem _ e)) f (by simp at hf; omega)]
    simp [MATCH]
  | @num r toks bs h8 _ _ ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.cons_append, noMatch, splitTok, ite_true, List.length_append, h8]
    rw [ite_eq_left (by omega)]
    simp only
    have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    rw [e1, e2, ih (fun e => hm (List.mem_cons_of_mem _ e)) f (by simp [h8] at hf; omega)]
    simp [MATCH]
  | @id r toks nm hne _ ih =>
    intro f hf; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hi : ∀ (m : List UInt64) (r' : List UInt64), identTok (m.flatMap (fun c => [1, c]) ++ 0 :: r') =
        some (m.flatMap (fun c => [1, c]) ++ [0], r') := by
      intro m r'; induction m with
      | nil => simp [identTok]
      | cons c m ih => simp [identTok, ih]
    simp only [List.cons_append, noMatch, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, hi, Option.map_some]
    rw [ih (fun e => hm (List.mem_cons_of_mem _ e)) f (by simp at hf; omega)]
    simp only [Bool.and_true, bne_iff_ne, ne_eq]
    intro e
    apply hm
    have : nm = [109, 97, 116, 99, 104] := by
      apply flat0_inj
      simp only [MATCH, List.cons.injEq, true_and] at e
      simpa using e
    subst this
    simp [matchTok]

/-- a token buffer has no scope markers: the frame passes it unchanged -/
theorem frame_id {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) :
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

/-- a token buffer has no pipeline tokens -/
theorem noPipe_tokL {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) :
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

/-- a token buffer without the name `match`, without `let x := []`, with no step clause first and without `_`
desugars to itself (it has no pipeline tokens: `noPipe_tokL`) -/
theorem dsN_id {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) (hm : matchTok ∉ toks) (hl : ts.length < 2 ^ 24)
    (hn : noNilLet (ts.length + 1) ts = true) (hs : noSwap (ts.length + 1) ts false = true)
    (hw : noWild (ts.length + 1) ts = true) : dsN ts = some ts := by
  have h0 : dsM ts = some ts := by
    unfold dsM; rw [frame_id ht _ (by omega) 0 (.inl rfl) [], Option.bind_some]
    unfold PipeSpec.pipe; rw [noPipe_tokL ht _ (by omega), ite_eq_left rfl, Option.bind_some]
    unfold ds0; rw [hn, ite_eq_right (by simp), ite_eq_left hl, ite_eq_left (noMatch_tok ht hm _ (by omega))]
  unfold dsN; rw [h0, Option.bind_some]
  unfold dsS; rw [ite_eq_left hs, Option.bind_some]
  unfold dsW; rw [ite_eq_left hw]

/-- the same, and no def named like a root name: `ds` is the identity -/
theorem ds_id {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) (hm : matchTok ∉ toks) (hl : ts.length < 2 ^ 24)
    (hn : noNilLet (ts.length + 1) ts = true) (hs : noSwap (ts.length + 1) ts false = true)
    (hw : noWild (ts.length + 1) ts = true) (hk : NameSpec.namesOk ts = true) : ds ts = some ts := by
  unfold ds; rw [dsN_id ht hm hl hn hs hw, Option.bind_some]
  unfold NameSpec.keep; rw [ite_eq_left hk]

end DsSpec
