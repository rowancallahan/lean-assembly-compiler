/- Nano/Enum/EnumCons: the enum lowering (PROTOTYPE, Nano/Enum/EnumSpec.lean) changes nothing in a text without
`inductive`: if `lower none` accepts such words, there is no enum and the words come back unchanged (`lower_noInd`).
So the prototype gives a program of today's language today's meaning, or rejects it. -/
import Nano.Enum.EnumSpec
namespace EnumSpec
open DsSpec (splitTok MATCH WITH WILD)

theorem findEn_nil (n : List UInt64) : findEn [] n = none := rfl

theorem ctorPat_nil (r : List (List UInt64)) : ctorPat [] r = none := by
  unfold ctorPat; split <;> simp [ctorOwners, findEn]

theorem matchEn_nil (r : List (List UInt64)) : matchEn [] r = none := by
  unfold matchEn; split <;> simp [ctorPat_nil]

/-- without a declaration the loop is the identity (when it accepts) -/
theorem go_nil (dn : List (List UInt64)) : ∀ (f : Nat) (ts : List (List UInt64)) (stk : List Cell)
    (pend : Option (Cell × Bool)) (es : List En) (o : List (List UInt64)),
    (∀ a ∈ ts, a ≠ INDUCTIVE) → (∀ c ∈ stk, c = none) → (pend = none ∨ pend = some (none, false)) →
    go none dn f ts [] stk pend = some (es, o) → (es = [] ∧ o = ts) := by
  intro f
  induction f with
  | zero => intro ts stk pend es o _ _ _ h; simp [go] at h
  | succ f ih =>
    intro ts stk pend es o hI hS hP h
    cases ts with
    | nil => simp [go] at h; exact ⟨h.1, h.2⟩
    | cons a r =>
      have hIr : ∀ b ∈ r, b ≠ INDUCTIVE := fun b hb => hI b (List.mem_cons_of_mem _ hb)
      have ha : a ≠ INDUCTIVE := hI a List.mem_cons_self
      have hSt : ∀ c ∈ stk.tail, c = none := fun c hc => hS c (List.mem_of_mem_tail hc)
      have step : ∀ (r' : List (List UInt64)) (stk' : List Cell) (pend' : Option (Cell × Bool)) (p : List (List UInt64)),
          (∀ b ∈ r', b ≠ INDUCTIVE) → (∀ c ∈ stk', c = none) → (pend' = none ∨ pend' = some (none, false)) →
          pre p (go none dn f r' [] stk' pend') = some (es, o) → (es = [] ∧ o = p ++ r') := by
        intro r' stk' pend' p h1 h2 h3 h4
        cases hg : go none dn f r' [] stk' pend' with
        | none => simp [pre, hg] at h4
        | some x =>
          obtain ⟨e1, e2⟩ := ih r' stk' pend' x.1 x.2 h1 h2 h3 (by rw [hg])
          simp [pre, hg] at h4
          exact ⟨by rw [← h4.1, e1], by rw [← h4.2, e2]⟩
      have hc : ∀ (c : Cell) (t : List Cell), c ∈ stk → (∀ d ∈ t, d = none) → ∀ d ∈ c :: t, d = none := by
        intro c t h1 h2 d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hS d h1
        · exact h2 d hd
      have hn : ∀ (t : List Cell), (∀ d ∈ t, d = none) → ∀ d ∈ (none : Cell) :: t, d = none := by
        intro t h2 d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · rfl
        · exact h2 d hd
      unfold go at h
      rw [matchEn_nil] at h
      by_cases c1 : a = [52] ∨ a = [53] ∨ a = WHERE ∨ a = DERIVING
      · rw [ite_eq_left c1] at h; exact absurd h (by simp)
      rw [ite_eq_right c1, ite_eq_right ha] at h
      by_cases c2 : a = [48] ∨ a = [49]
      · rw [ite_eq_left c2] at h
        cases r with
        | nil => exact absurd h (by simp)
        | cons n r' => exact step r' stk pend [a, n] (fun b hb => hIr b (List.mem_cons_of_mem _ hb)) hS hP h
      rw [ite_eq_right c2] at h
      by_cases c3 : a = [1]
      · rw [ite_eq_left c3] at h
        cases r with
        | nil => exact absurd h (by simp)
        | cons n r' => exact step (n :: r') [none] none [a] hIr (hn [] (by simp)) (Or.inl rfl) h
      rw [ite_eq_right c3] at h
      by_cases c4 : a = [6]
      · rw [ite_eq_left c4] at h; exact step r (none :: stk) pend [a] hIr (hn stk hS) hP h
      rw [ite_eq_right c4] at h
      by_cases c5 : a = [7]
      · rw [ite_eq_left c5] at h
        by_cases c6 : stk.length ≤ 1
        · rw [ite_eq_left c6] at h; exact absurd h (by simp)
        · rw [ite_eq_right c6] at h; exact step r stk.tail pend [a] hIr hSt hP h
      rw [ite_eq_right c5] at h
      by_cases c7 : a = MATCH
      · rw [ite_eq_left c7] at h
        rcases hP with rfl | rfl
        · have := step r stk (some (none, false)) [MATCH] hIr hS (Or.inr rfl) h
          rw [c7]; exact this
        · exact absurd h (by simp)
      rw [ite_eq_right c7] at h
      by_cases c8 : a = WITH
      · rw [ite_eq_left c8] at h
        rcases hP with rfl | rfl
        · exact absurd h (by simp)
        · have := step r (none :: stk.tail) none [WITH] hIr (hn _ hSt) (Or.inl rfl) h
          rw [c8]; exact this
      rw [ite_eq_right c8] at h
      by_cases c9 : a = [18]
      · rw [ite_eq_left c9] at h
        cases stk with
        | nil =>
          cases r with
          | nil => exact step [] [] pend [a] hIr hS hP h
          | cons n r' => exact step (n :: r') [] pend [a] hIr hS hP h
        | cons c t =>
          have hcn : c = none := hS c List.mem_cons_self
          subst hcn
          cases r with
          | nil => exact step [] _ pend [a] hIr hS hP h
          | cons n r' => exact step (n :: r') _ pend [a] hIr hS hP h
      rw [ite_eq_right c9] at h
      exact step r stk pend [a] hIr hS hP h

/-- the tokens of words flatten back to the words -/
theorem toksOf_flatten : ∀ (f : Nat) (ws : List UInt64) (ts : List (List UInt64)), toksOf f ws = some ts → ts.flatten = ws := by
  intro f
  induction f with
  | zero => intro ws ts h; cases ws <;> simp [toksOf] at h; simp [h]
  | succ f ih =>
    intro ws ts h
    cases ws with
    | nil => simp [toksOf] at h; simp [h]
    | cons w r =>
      simp only [toksOf] at h
      cases hs : splitTok (w :: r) with
      | none => simp [hs] at h
      | some p =>
        obtain ⟨a, r'⟩ := p
        simp only [hs, Option.bind_some] at h
        cases ht : toksOf f r' with
        | none => simp [ht] at h
        | some t =>
          simp only [ht, Option.map_some, Option.some.injEq] at h
          subst h
          have h1 := ih r' t ht
          have h2 : ∀ (l : List UInt64), splitTok l = some (a, r') → l = a ++ r' := by
            intro l hl
            unfold splitTok at hl
            split at hl
            · simp at hl
            · rename_i k rr
              split at hl
              · rename_i hk
                split at hl
                · simp only [Option.some.injEq, Prod.mk.injEq] at hl
                  rw [← hl.1, ← hl.2, hk]; simp [List.take_append_drop]
                · simp at hl
              · split at hl
                · rename_i hk14
                  cases hi : DsSpec.identTok rr with
                  | none => simp [hi] at hl
                  | some q =>
                    simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
                    have hid : ∀ (x w y : List UInt64), DsSpec.identTok x = some (w, y) → x = w ++ y := by
                      intro x
                      induction x using DsSpec.identTok.induct with
                      | case1 r => intro w y hx; simp [DsSpec.identTok] at hx; rw [← hx.1, ← hx.2]; rfl
                      | case2 b r ih2 =>
                        intro w y hx
                        simp only [DsSpec.identTok] at hx
                        cases hq : DsSpec.identTok r with
                        | none => simp [hq] at hx
                        | some z =>
                          simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
                          rw [← hx.1, ← hx.2, List.cons_append, List.cons_append, ← ih2 z.1 z.2 hq]
                      | case3 x h1 h2 => intro w y hx; unfold DsSpec.identTok at hx; split at hx <;> simp_all
                    rw [← hl.1, ← hl.2, hk14, List.cons_append, ← hid rr q.1 q.2 hi]
                · simp only [Option.some.injEq, Prod.mk.injEq] at hl
                  rw [← hl.1, ← hl.2]; rfl
          rw [List.flatten_cons, h1, ← h2 _ hs]

/-- **conservative**: words without the identifier `inductive` that the lowering accepts have no enum and are unchanged -/
theorem lower_noInd (ws : List UInt64) (n : Nat) (o : List UInt64)
    (hI : ∀ ts, toksOf (ws.length + 1) ws = some ts → ∀ a ∈ ts, a ≠ INDUCTIVE)
    (h : lower none ws = some (n, o)) : (n = 0 ∧ o = ws) := by
  unfold lower at h
  cases ht : toksOf (ws.length + 1) ws with
  | none => simp [ht] at h
  | some ts =>
    simp only [ht, Option.bind_some] at h
    cases hg : go none (defNames ts) (ts.length + 1) ts [] [none] none with
    | none => simp [hg] at h
    | some x =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := go_nil (defNames ts) (ts.length + 1) ts [none] none x.1 x.2 (hI ts ht) (by simp) (Or.inl rfl) (by rw [hg])
      exact ⟨by rw [← h.1, e1]; rfl, by rw [← h.2, e2, toksOf_flatten _ _ _ ht]⟩

/-- **a text of today's language keeps its meaning**: if the prototype accepts a text whose words have no `inductive`,
its Exprs are `ExprSpec.emitXs`'s chain on the lexer's own words (`emitWs`; `emitXs_eq`) -/
theorem emitXsE_noInd (src : List UInt8) (ws : List UInt64) (lv : List UInt8) (o : List (String × ExprSpec.X × ExprSpec.X))
    (hl : lexE src = some (ws, lv))
    (hI : ∀ ts, toksOf (ws.length + 1) ws = some ts → ∀ a ∈ ts, a ≠ INDUCTIVE)
    (h : emitXsE src = .ok o) : emitWs ws (LaySpec.layOk lv) = .ok o := by
  unfold emitXsE at h
  simp only [hl] at h
  cases hw : lower none ws with
  | none => simp [hw] at h
  | some p =>
    obtain ⟨n, w⟩ := p
    obtain ⟨rfl, rfl⟩ := lower_noInd ws n w hI hw
    simpa [hw] using h

end EnumSpec
