/- Nano/Parser/ParRunExprInv: inversion lemmas for the expression frames (if / let / pair-let / parens / tuples / primary). -/
import Nano.Parser.ParRunExpr
namespace ParRun
open ParSpec

set_option hygiene false in
macro "inv_auto" : tactic => `(tactic| (
  simp only [stepF] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try (obtain ⟨rfl, rfl⟩ := h)) <;> simp_all))

theorem ifCmp_inv {tl st k st'} (h : stepF (.ifCmp tl) st = some (k, st')) :
    ∃ c r, (st.toks = .k 23 :: r ∧ c = 1 ∨ st.toks = .k 20 :: r ∧ c = 2 ∨ st.toks = .k 60 :: r ∧ c = 4) ∧ k = [.expr 0 2, .ifThen c tl] ∧ st' = { st with toks := r } := by
  inv_auto

theorem ifThen_inv {c tl st k st'} (h : stepF (.ifThen c tl) st = some (k, st')) :
    ∃ r, st.toks = .k 33 :: r ∧ k = [.expr 0 (bm tl), .ifElse, .expr 0 (bm tl), .mkIte c] ∧ st' = { st with toks := r } := by
  inv_auto

theorem ifElse_inv {st k st'} (h : stepF .ifElse st = some (k, st')) :
    ∃ r, st.toks = .k 34 :: r ∧ k = [] ∧ st' = { st with toks := r } := by
  inv_auto

theorem mkIte_inv {c st k st'} (h : stepF (.mkIte c) st = some (k, st')) :
    ∃ e t b a rest w, st.vals = e :: t :: b :: a :: rest ∧ (∃ c1, joinS a.sh b.sh = some c1 ∧ (c1 = none ∨ c1 = some .uw ∨ c1 = some .nt ∨ c1 = some .b8 ∨ c1 = some .big ∨ c1 = some .w32 ∨ c1 = some .huge)) ∧ joinS t.sh e.sh = some w ∧ k = [] ∧
      st' = { st with vals := RN.mk 4 c 0 w (t.pend || e.pend) [a, b, t, e] :: rest,
                      arena := st.arena ++ [RN.mk 4 c 0 w (t.pend || e.pend) [a, b, t, e]] } := by
  simp only [stepF] at h
  split at h
  · rename_i e t b a rest hv
    split at h
    · rename_i c1 w hc1 hw
      split at h
      · rename_i h1
        obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h
        simp at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨_, rfl⟩ := mkNode_inv hm
        exact ⟨e, t, b, a, rest, w, hv, ⟨c1, hc1, h1⟩, hw, rfl, by simp [hv]⟩
      · simp at h
    · simp at h
  · simp at h

theorem letStart_inv {tl st k st'} (h : stepF (.letStart tl) st = some (k, st')) :
    (∃ x r, st.toks = .id x :: .k 9 :: r ∧ k = [.expr 0 0, .letSemi x tl] ∧ st' = { st with toks := r }) ∨
    (∃ r, st.toks = .k 6 :: r ∧ k = [.letPairX tl] ∧ st' = { st with toks := r }) := by
  inv_auto

theorem letSemi_inv {x tl st k st'} (h : stepF (.letSemi x tl) st = some (k, st')) :
    ∃ r v rest, st.toks = .k 13 :: r ∧ st.vals = v :: rest ∧
      k = [.expr 0 (bm tl), .letEnd st.nx st.binds.length] ∧
      st' = { st with toks := r, nx := st.nx + cw v.sh, binds := st.binds ++ [⟨x, st.nx, some (ntS v.sh), false⟩] } := by
  inv_auto

theorem letEnd_inv {s d st k st'} (h : stepF (.letEnd s d) st = some (k, st')) :
    ∃ body v rest, st.vals = body :: v :: rest ∧ k = [] ∧
      st' = { st with binds := st.binds.take d, vals := RN.mk 5 s (cw v.sh) body.sh body.pend [v, body] :: rest,
                      arena := st.arena ++ [RN.mk 5 s (cw v.sh) body.sh body.pend [v, body]] } := by
  simp only [stepF] at h
  split at h
  · rename_i body v rest hv
    obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h
    simp at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨_, rfl⟩ := mkNode_inv hm
    exact ⟨body, v, rest, hv, rfl, by simp [hv]⟩
  · simp at h

theorem letPairX_inv {tl st k st'} (h : stepF (.letPairX tl) st = some (k, st')) :
    ∃ x r, st.toks = .id x :: .k 15 :: r ∧ k = [.letPairY x tl] ∧ st' = { st with toks := r } := by
  inv_auto

theorem letPairY_inv {x tl st k st'} (h : stepF (.letPairY x tl) st = some (k, st')) :
    ∃ y r, st.toks = .id y :: .k 7 :: .k 9 :: r ∧ k = [.expr 0 0, .stash x, .letPairSemi y tl] ∧ st' = { st with toks := r } := by
  inv_auto

theorem stash_eq (x : List Nat) (st : St) : stepF (.stash x) st = some ([], { st with stash := x }) := rfl

theorem letPairSemi_inv {y tl st k st'} (h : stepF (.letPairSemi y tl) st = some (k, st')) :
    ∃ r v rest l rr x, st.toks = .k 13 :: r ∧ st.vals = v :: rest ∧ st.stash = some x ∧ v.sh = some (.p l rr) ∧
      k = [.expr 0 (bm tl), .letEnd st.nx st.binds.length] ∧
      st' = { st with toks := r, nx := st.nx + cw v.sh,
                      binds := st.binds ++ [⟨x, st.nx, some l, false⟩, ⟨y, st.nx + l.width, some rr, false⟩] } := by
  inv_auto
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

theorem parenClose_inv {st k st'} (h : stepF .parenClose st = some (k, st')) :
    (∃ r, st.toks = .k 7 :: r ∧ k = [] ∧ st' = { st with toks := r }) ∨
    (∃ r, st.toks = .k 15 :: r ∧ k = [.expr 0 0, .tupRest, .mkPair] ∧ st' = { st with toks := r }) := by
  inv_auto

theorem tupRest_inv {st k st'} (h : stepF .tupRest st = some (k, st')) :
    (∃ r, st.toks = .k 7 :: r ∧ k = [] ∧ st' = { st with toks := r }) ∨
    (∃ r, st.toks = .k 15 :: r ∧ k = [.expr 0 0, .tupRest, .mkPair] ∧ st' = { st with toks := r }) := by
  inv_auto

theorem mkPair_inv {st k st'} (h : stepF .mkPair st = some (k, st')) :
    ∃ y x rest l r, st.vals = y :: x :: rest ∧ uwS x.sh = l ∧ uwS y.sh = r ∧ x.pend = false ∧ y.pend = false ∧
      k = [] ∧
      st' = { st with ty := some (.p l r), vals := RN.mk 6 2 0 (some (.p l r)) false [x, y] :: rest,
                      arena := st.arena ++ [RN.mk 6 2 0 (some (.p l r)) false [x, y]] } := by
  simp only [stepF] at h
  split at h
  · rename_i y x rest hv
    split at h
    · simp at h
    · split at h
      · simp at h
      obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h
      simp at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨_, rfl⟩ := mkNode_inv hm
      refine ⟨y, x, rest, _, _, hv, rfl, rfl, ?_, ?_, rfl, by simp [hv]⟩ <;> simp_all
  · simp at h

theorem expr_eq (m md : Nat) (st : St) : stepF (.expr m md) st = some ([.prim md, .binLoop m], st) := rfl


/-- the cases of a primary (task 3); `tl = (md == 1)` -/
inductive PrimCase (md : Nat) (st : St) : List Frame → St → Prop
  | ifs {r} : md ≠ 2 → st.toks = .k 32 :: r → PrimCase md st [.expr 0 2, .ifCmp (md == 1)] { st with toks := r }
  | lets {r} : md ≠ 2 → st.toks = .k 2 :: r → PrimCase md st [.letStart (md == 1)] { st with toks := r }
  | leaf {st1} : AtomLeaf st st1 → (∀ x r, st.toks = .id x :: r → (findB st.binds x).isSome) → PrimCase md st [] st1
  | paren {r} : st.toks = .k 6 :: r → PrimCase md st [.expr 0 (bm (md == 1)), .parenClose] { st with toks := r }
  | self {x r} : st.toks = .id x :: r → findB st.binds x = none → findD (rows st) x = some st.defs.length → st.arm = true →
      PrimCase md st [.selfArgs (!(md == 1))] { st with toks := r }
  | call {x r j} : st.toks = .id x :: r → findB st.binds x = none → findD (rows st) x = some j → j ≠ st.defs.length →
      PrimCase md st [.args (.df j) (arity st (.df j)), .mkCallN (.df j) st.vals.length] { st with toks := r }
  | primTok {t r} : st.toks = .k t :: r → 38 < t → t < 48 →
      PrimCase md st [.args (.pr (t - 38)) (primAr (t - 38)), .mkCallN (.pr (t - 38)) st.vals.length] { st with toks := r }
  | mark {t r} : st.toks = .k t :: r → 128 < t ∧ t < 135 →
      PrimCase md st [.args (.pr (t - 119)) (primAr (t - 119)), .mkCallN (.pr (t - 119)) st.vals.length] { st with toks := r }

theorem prim_inv {md st k st'} (h : stepF (.prim md) st = some (k, st')) : PrimCase md st k st' := by
  simp only [stepF] at h
  split at h
  · simp at h
  · rename_i hmd
    split at h
    · rename_i r ht
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .ifs (fun h2 => hmd ⟨h2, Or.inl (by simp [ht])⟩) ht
    · rename_i r ht
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .lets (fun h2 => hmd ⟨h2, Or.inr (by simp [ht])⟩) ht
    · rename_i v r ht
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .leaf (.num ht) (fun x r' h' => by rw [ht] at h'; cases h')
    · rename_i r ht
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .paren ht
    · rename_i x r ht
      split at h
      · rename_i bd hb
        obtain ⟨st1, hl, he⟩ := Option.map_eq_some_iff.mp h
        simp at he; obtain ⟨rfl, rfl⟩ := he
        exact .leaf (.loc ht hb hl) (fun x' r' h' => by rw [ht] at h'; cases h'; simp [hb])
      · rename_i hb
        split at h
        · simp at h
        · rename_i j hj
          split at h
          · rename_i hjd
            split at h
            · simp at h; obtain ⟨rfl, rfl⟩ := h
              rename_i htl
              subst hjd
              exact .self ht hb hj htl
            · simp at h
          · rename_i hjd
            simp at h; obtain ⟨rfl, rfl⟩ := h
            exact .call ht hb hj hjd
    · rename_i r ht
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .leaf (.nil ht) (fun x r' h' => by rw [ht] at h'; cases h')
    · rename_i t r ht
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h
        exact .primTok ht ‹_ ∧ _ ∧ _›.2.1 ‹_ ∧ _ ∧ _›.2.2
      split at h
      · rename_i c; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact .mark ht c
      · simp at h
    · simp at h

end ParRun
