import Depfree.DefeqB
import Depfree.KnotBPf3
import ConLeche.Verify.Level

/-! DEPFREE defeq pilot (FABLE): `e60` refines con-leche's `defeqBodyI .verified`, on the QUICK part of the slice
(node equality; sort/sort through `q17`), against ANY knot record. The delta loop (ops 1–4) and the theorem for the
whole slice (`e60_ok`, `e60_knot`) are in DefeqBPf2.lean. -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Depfree
open ConLeche Cached

/-- the level-memo invariant (con-leche's `CSOKF`, minus `lnz`): entries are the pure functions' values -/
structure LI (st : CState) : Prop where
  lsimp : ∀ u v, st.lsimpC[u]? = some v → v = Level.simplify u
  eqv : ∀ l r b, st.eqvC[(l, r)]? = some b → Level.isEquiv l r = some b

/-- the fields `KR` reads are untouched -/
structure Frm (st st' : CState) : Prop where
  f0 : st'.whnfCoreC = st.whnfCoreC
  f1 : st'.whnfC = st.whnfC
  f2 : st'.inferC = st.inferC
  f3 : st'.whnfCoreCheapC = st.whnfCoreCheapC
  f4 : st'.instC = st.instC
  f5 : st'.constValAt = st.constValAt
  f6 : st'.constTyAt = st.constTyAt

theorem Frm.same {st : CState} : Frm st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem body_refl (r : CoreFnsI) (fe : FEnv) (d : Nat) (a : Expr) (st : CState) :
    (defeqBodyI .verified r fe d a a).run st = .ok (true, st) := by
  simp [defeqBodyI]
  rfl

macro "fin60" l:ident r:ident : tactic => `(tactic| (
  rw [Level.isEquiv_eq_withoutPtr]
  by_cases hs : Level.simplify $l = Level.simplify $r
  · simp only [hs, beq_self_eq_true, if_true]; exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hb : (Level.simplify $l == Level.simplify $r) = false := by simpa using hs
    simp only [hb, Bool.false_eq_true, if_false, hs]
    simp only [Level.leq, Bind.bind, Option.bind]
    cases Level.leqCore Level.defaultFuel (Level.simplify $l) (Level.simplify $r) 0 with
    | none => exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | some b1 =>
      cases b1 with
      | false => exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      | true =>
        cases Level.leqCore Level.defaultFuel (Level.simplify $r) (Level.simplify $l) 0 with
        | none => exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        | some b2 => exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))

theorem isEquivLM_ok {st : CState} (h : LI st) (l r : Level) :
    ∃ st', (isEquivLM l r).run st = .ok (Level.isEquiv l r, st') ∧ Frm st st' := by
  unfold isEquivLM
  by_cases hlr : (l == r) = true
  · rw [if_pos hlr]; exact ⟨st, by rw [Level.isEquiv_of_beq hlr]; rfl, Frm.same⟩
  rw [if_neg hlr]
  simp only [StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure]
  have hins : ∀ {u x : Level}, (st.lsimpC.insert l l.simplify)[u]? = some x → x = u.simplify := by
    intro u x hu
    rw [Std.HashMap.getElem?_insert] at hu
    split at hu
    · rename_i hb; have := eq_of_beq hb; subst this; injection hu with hu; exact hu.symm
    · exact h.lsimp _ _ hu
  cases hc : st.eqvC[(l, r)]? with
  | some b => exact ⟨st, by rw [h.eqv l r b hc], Frm.same⟩
  | none =>
    simp only []
    cases h1 : st.lsimpC[l]? with
    | some x1 =>
      have := h.lsimp _ _ h1; subst this
      simp only []
      cases h2 : st.lsimpC[r]? with
      | some x2 => have := h.lsimp _ _ h2; subst this; simp only []; fin60 l r
      | none => simp only []; fin60 l r
    | none =>
      simp only []
      cases h2 : (st.lsimpC.insert l l.simplify)[r]? with
      | some x2 => have := hins h2; subst this; simp only []; fin60 l r
      | none => simp only []; fin60 l r

theorem KR.frame {nms : List Name} {lits : List Literal} {fe : FEnv} {cp : UInt64} {NN NM : Nat} {et cb : Buf}
    {vb : UInt64} {pt : Buf} {a : T5} {st st' : CState} (hK : KR nms lits fe cp NN NM et cb vb pt a st)
    (hf : Frm st st') : KR nms lits fe cp NN NM et cb vb pt a st' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := hf
  exact ⟨k1, k2, by simpa only [f0, f1, f2, f3] using k3, by simpa only [f4] using k4, by simpa only [f5] using k5,
    by simpa only [f6] using k6, k7⟩

theorem body_sort (r : CoreFnsI) (fe : FEnv) (d : Nat) (u w : Level) (st st' : CState) (b : Bool) (hne : u ≠ w)
    (h : (isEquivLM u w).run st = .ok (some b, st')) :
    (defeqBodyI .verified r fe d (.sort u) (.sort w)).run st = .ok (b, st') := by
  simp [defeqBodyI, quickDefEqI, Expr.isBoolTrue, hne]
  rw [show StateT.run (isEquivLM u w) st = _ from h]
  rfl

theorem tag_sort {e : Expr} (h : tagX e = 7) : ∃ u, e = .sort u := by
  cases e <;> simp [tagX] at h
  exact ⟨_, rfl⟩

section
variable (nms : List Name) (lits : List Literal) (fe : FEnv) (cp : UInt64) (NN NM : Nat) (et cb : Buf)
  (vb : UInt64) (pt : Buf)

/-- the per-call claim of a defeq op: if nk answers (`≠ U`), con-leche's computation `m` succeeds from `st` with
the verdict `answer == 1`, the states stay related, and the arena only grew -/
def ResD (a b : T5) (st : CState) (m : CheckCM Bool) : Prop :=
  b.2.2.2.2 ≠ U → ∃ st', m.run st = .ok (b.2.2.2.2 == 1, st') ∧ KR nms lits fe cp NN NM et cb vb pt b st' ∧
    Frm st st' ∧ (∃ L, b.2.1 = a.2.1 ++ L)
end

section
variable {nms : List Name} {lits : List Literal} {fe : FEnv} {cp : UInt64} {NN NM : Nat} {et cb : Buf}
  {vb : UInt64} {pt : Buf}

/-- **`e60`'s BODY op refines `defeqBodyI .verified` on the quick slice** (same node, or `a` a sort): any answer
other than `U` is con-leche's verdict, against ANY knot record `r` (the quick slice makes no knot call).
`hN1` is `q17_sound`'s bound on the name table (`Glob` has `< 2^64`). The arena bound `q17_sound` needs
(`< 2^41`) comes from `e60`'s own guard `bsize s < 2^32` (it copies the arena for `q17`). -/
theorem e60_quick (hG : Glob nms lits) (hN1 : nms.length < 2 ^ 64 - 1) (r : CoreFnsI) (n : Nat) (l f d x y : UInt64)
    (mt s ht : Buf) (na v : UInt64) (st : CState) (ea eb : Expr)
    (hx : ExIn nms lits s x.toNat ea) (hy : ExIn nms lits s y.toNat eb)
    (hK : KR nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v) st) (hL : LI st) (hv : v ≠ U)
    (hq : x = y ∨ bget s (3 * x) = 7) :
    ResD nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v)
      (e60 (n + 1) et cb vb pt cp 0 l f d x y (mt, s, ht, na, v)) st (defeqBodyI .verified r fe d.toNat ea eb) := by
  have hs : s.length < 2 ^ 64 := s64 hK.aj
  simp (config := { decide := true }) only [e60, bU hv, Bool.false_eq_true, if_false, if_true]
  by_cases hxy : x = y
  · subst hxy
    have := ExIn_det hx hy; subst this
    simp only [beq_self_eq_true, if_true]
    intro _
    exact ⟨st, by rw [body_refl]; rfl, hK.setv, Frm.same, [], by simp⟩
  · have hx7 : bget s (3 * x) = 7 := by rcases hq with h | h; exact absurd h hxy; exact h
    simp only [ne_of_beq_false hxy, Bool.false_eq_true, if_false]
    by_cases hy7 : bget s (3 * y) = 7
    case neg => simp only [ne_of_beq_false hy7, Bool.false_eq_true, if_false]; exact fun h => absurd rfl h
    simp (config := { decide := true }) only [hx7, hy7, if_true]
    obtain ⟨u, rfl⟩ := tag_sort (by rw [← rdX_tag hx hs]; exact hx7)
    obtain ⟨w, rfl⟩ := tag_sort (by rw [← rdX_tag hy hs]; exact hy7)
    have hne : u ≠ w := by
      intro h; subst h; exact hxy (node_inj hG hK.aj hx hy)
    by_cases g : bsize s < 4294967296
    case neg => simp only [g, if_false]; exact fun h => absurd rfl h
    have h32 : s.length < 4294967296 := bsize_lt hs g
    have h41 : s.length < 2 ^ 41 := by omega
    simp only [g, if_true, b17_id h32]
    unfold ResD; dsimp only
    intro hU
    have hq17 := q17_sound (x := bget s (3 * x + 1)) (y := bget s (3 * y + 1)) hK.aj.len.1 h41 hG.inj hN1
      (rdX_sort hx hs) (rdX_sort hy hs) hU
    obtain ⟨st', hr, hf⟩ := isEquivLM_ok hL u w
    rw [hq17] at hr
    exact ⟨st', body_sort r fe d.toNat u w st st' _ hne hr, (hK.frame hf).setv, hf, [], by simp⟩

/-- at the knot: the body `e60` op 0 mirrors is the one `(coreKnotI .verified fe (l+1)).defeq` runs on a `defeqC`
miss (`memoBI`); the memo itself is not mirrored in this pilot. -/
theorem e60_quick_knot (hG : Glob nms lits) (hN1 : nms.length < 2 ^ 64 - 1) (n : Nat) (l f d x y : UInt64)
    (mt s ht : Buf) (na v : UInt64) (st : CState) (ea eb : Expr)
    (hx : ExIn nms lits s x.toNat ea) (hy : ExIn nms lits s y.toNat eb)
    (hK : KR nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v) st) (hL : LI st) (hv : v ≠ U)
    (hq : x = y ∨ bget s (3 * x) = 7) :
    ResD nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v)
      (e60 (n + 1) et cb vb pt cp 0 l f d x y (mt, s, ht, na, v)) st
      (defeqBodyI .verified (Kn fe l) fe d.toNat ea eb) :=
  e60_quick hG hN1 _ n l f d x y mt s ht na v st ea eb hx hy hK hL hv hq
end

end Depfree
