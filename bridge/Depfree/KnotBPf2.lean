import Depfree.KnotBPf1
import ConLeche.Cached.CoreC

/-! DEPFREE M3c pilot (B), part 2: the state relation (arena, environment, memo table vs `CState`), the memo
lemmas, and the monad lemmas. -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Depfree
open ConLeche Cached

abbrev T5 := Buf × Buf × Buf × UInt64 × UInt64

variable {nms : List Name} {lits : List Literal}

/-! ## Memo relation: nk's entries `(κ, node, 0) ↦ value` against one of con-leche's `Expr`-keyed maps -/

def MRel (nms : List Name) (lits : List Literal) (κ : UInt64) (M : K3 → Option UInt64) (s : Buf)
    (mp : Std.HashMap Expr Expr) : Prop :=
  (∀ e r, mp[e]? = some r → ∃ k v, ExIn nms lits s k.toNat e ∧ M (κ, k, 0) = some v ∧ ExIn nms lits s v.toNat r) ∧
  (∀ k v, M (κ, k, 0) = some v → ∃ e r, ExIn nms lits s k.toNat e ∧ mp[e]? = some r ∧ ExIn nms lits s v.toNat r)

theorem MRel.mono {κ : UInt64} {M : K3 → Option UInt64} {s : Buf} {mp : Std.HashMap Expr Expr} (L : Buf)
    (h : MRel nms lits κ M s mp) : MRel nms lits κ M (s ++ L) mp :=
  ⟨fun e r he => let ⟨k, v, a, b, c⟩ := h.1 e r he; ⟨k, v, a.mono L, b, c.mono L⟩,
   fun k v hk => let ⟨e, r, a, b, c⟩ := h.2 k v hk; ⟨e, r, a.mono L, b, c.mono L⟩⟩

/-- the hash-consing facts `ExAt_inj` needs, packed -/
structure Glob (nms : List Name) (lits : List Literal) : Prop where
  un : Uniq nms
  ul : Uniq lits
  inj : Inj nms
  nl : nms.length < 2 ^ 64

theorem node_inj {cp : UInt64} {NN : Nat} {s ht : Buf} {na : UInt64} (hG : Glob nms lits) (hA : AJ cp NN s ht na)
    {k k' : UInt64} {e : Expr} (h : ExIn nms lits s k.toNat e) (h' : ExIn nms lits s k'.toNat e) : k = k' := by
  have hl := hA.len.1
  have := ExAt_inj hA.hc hA.pd hA.sr hG.un hG.ul e _ _ (fit_lt hl h) (fit_lt hl h') h.1 h'.1
  exact UInt64.toNat_inj.mp this

/-- a hit: nk's value encodes con-leche's -/
theorem MRel.hit {cp : UInt64} {NN : Nat} {ht : Buf} {na : UInt64} {κ : UInt64} {M : K3 → Option UInt64} {s : Buf}
    {mp : Std.HashMap Expr Expr} (hG : Glob nms lits) (hA : AJ cp NN s ht na) (h : MRel nms lits κ M s mp)
    {x v : UInt64} {e : Expr} (hx : ExIn nms lits s x.toNat e) (hm : M (κ, x, 0) = some v) :
    ∃ r, mp[e]? = some r ∧ ExIn nms lits s v.toNat r := by
  obtain ⟨e', r, a, b, c⟩ := h.2 x v hm
  rw [ExIn_det hx a]; exact ⟨r, b, c⟩

/-- a miss is a miss -/
theorem MRel.miss {cp : UInt64} {NN : Nat} {ht : Buf} {na : UInt64} {κ : UInt64} {M : K3 → Option UInt64} {s : Buf}
    {mp : Std.HashMap Expr Expr} (hG : Glob nms lits) (hA : AJ cp NN s ht na) (h : MRel nms lits κ M s mp)
    {x : UInt64} {e : Expr} (hx : ExIn nms lits s x.toNat e) (hm : M (κ, x, 0) = none) : mp[e]? = none := by
  cases he : mp[e]? with
  | none => rfl
  | some r =>
    obtain ⟨k, v, a, b, c⟩ := h.1 e r he
    rw [node_inj hG hA hx a, b] at hm; cases hm

/-- insertion at a miss -/
theorem MRel.ins {cp : UInt64} {NN : Nat} {ht : Buf} {na : UInt64} {κ : UInt64} {M : K3 → Option UInt64} {s : Buf}
    {mp : Std.HashMap Expr Expr} (hG : Glob nms lits) (hA : AJ cp NN s ht na) (h : MRel nms lits κ M s mp)
    {x v : UInt64} {e r : Expr} (hx : ExIn nms lits s x.toNat e) (hv : ExIn nms lits s v.toNat r)
    (hm : M (κ, x, 0) = none) : MRel nms lits κ (upd M (κ, x, 0) v) s (mp.insert e r) := by
  have hmiss := h.miss hG hA hx hm
  constructor
  · intro e' r' he'
    rw [Std.HashMap.getElem?_insert] at he'
    by_cases hee : e = e'
    · subst hee; simp at he'; subst he'; exact ⟨x, v, hx, by simp [upd], hv⟩
    · simp [hee] at he'
      obtain ⟨k, v', a, b, c⟩ := h.1 e' r' he'
      refine ⟨k, v', a, ?_, c⟩
      simp only [upd]; split
      · rename_i hk; simp only [Prod.mk.injEq] at hk; rw [hk.2.1, hm] at b; cases b
      · exact b
  · intro k v' hk
    simp only [upd] at hk; split at hk
    · rename_i hkx; simp only [Prod.mk.injEq] at hkx; cases hk; rw [hkx.2.1]
      exact ⟨e, r, hx, by simp, hv⟩
    · obtain ⟨e', r', a, b, c⟩ := h.2 k v' hk
      refine ⟨e', r', a, ?_, c⟩
      rw [Std.HashMap.getElem?_insert]
      by_cases hee : e = e'
      · subst hee; rw [hmiss] at b; cases b
      · simp [hee, b]

/-- an update at another κ leaves the relation alone -/
theorem MRel.other {κ κ' : UInt64} {M : K3 → Option UInt64} {s : Buf} {mp : Std.HashMap Expr Expr}
    (h : MRel nms lits κ M s mp) (hne : κ ≠ κ') (x v : UInt64) : MRel nms lits κ (upd M (κ', x, 0) v) s mp := by
  have e : ∀ k, upd M (κ', x, 0) v (κ, k, 0) = M (κ, k, 0) := by
    intro k; simp only [upd]; split
    · rename_i hk; simp only [Prod.mk.injEq] at hk; exact absurd hk.1 hne
    · rfl
  exact ⟨fun e' r he => let ⟨k, v', a, b, c⟩ := h.1 e' r he; ⟨k, v', a, by rw [e]; exact b, c⟩,
    fun k v' hk => h.2 k v' (by rw [← e]; exact hk)⟩

/-! ## The state relation -/

/-- the `lk` word of a literal: 0 nat, 1 str -/
def lkd : Literal → Nat
  | .natVal _ => 0
  | .strVal _ => 1

section
variable (nms lits) (fe : FEnv) (cp : UInt64) (NN NM : Nat) (et cb : Buf) (vb : UInt64) (pt lk gw : Buf)

/-- nk's state `(mt, s, ht, na, ·)` against con-leche's `CState` -/
structure KR (a : T5) (st : CState) : Prop where
  aj : AJ cp NN a.2.1 a.2.2.1 a.2.2.2.1
  env : EnvRel nms lits a.2.1 cb et vb.toNat fe.find?
  tab : ∃ M, Inv (hc31 cp) a.1 NM M ∧ MRel nms lits 0 M a.2.1 st.whnfCoreC ∧ MRel nms lits 1 M a.2.1 st.whnfC ∧
    MRel nms lits 2 M a.2.1 st.inferC ∧ MRel nms lits 3 M a.2.1 st.whnfCoreCheapC
  ic : ∀ e vs d r, st.instC[(e, vs, d)]? = some r → r = Expr.instantiateListC e vs d
  cv : ∀ n us i, st.constValAt[(n, us)]? = some i →
    ∃ c v h, fe.find? n = some (.defnInfo c v h) ∧ i = Expr.instLevelParams c.levelParams us v
  ct : ∀ n us i, st.constTyAt[(n, us)]? = some i →
    ∃ ci, fe.find? n = some ci ∧ i = Expr.instLevelParams ci.toConstantVal.levelParams us ci.toConstantVal.type
  pj : ProjRel nms lits a.2.1 cb pt vb.toNat fe.find?
  lkr : ∀ i l, lits[i]? = some l → w lk i = lkd l
  gr : GRel gw fe.find?
  gn : w gw 2 ≠ 18446744073709551615 → nms[w gw 2]? = some natName
  gs : w gw 3 ≠ 18446744073709551615 → nms[w gw 3]? = some stringName

/-- the per-call claim: if nk answers, con-leche's computation `m` succeeds from `st` with the encoded value, the
states stay related, and the arena only grew -/
def Res (a b : T5) (st : CState) (m : CheckCM Expr) : Prop :=
  b.2.2.2.2 ≠ U → ∃ e' st', m.run st = .ok (e', st') ∧ KR nms lits fe cp NN NM et cb vb pt lk gw b st' ∧
    (∃ L, b.2.1 = a.2.1 ++ L) ∧ ExIn nms lits b.2.1 b.2.2.2.2.toNat e'

end

/-! ## Monad lemmas -/

theorem run_pure {α : Type} (x : α) (st : CState) : (pure x : CheckCM α).run st = .ok (x, st) := rfl

theorem run_bind {α β : Type} {x : CheckCM α} {f : α → CheckCM β} {st st1 : CState} {a : α}
    (h : x.run st = .ok (a, st1)) : (x >>= f).run st = (f a).run st1 := by
  simp only [StateT.run_bind, h]; rfl

theorem memoEI_hit {get' : CState → Std.HashMap Expr Expr} {set' : CState → Std.HashMap Expr Expr → CState}
    {f : Nat → Expr → CheckCM Expr} {d : Nat} {e r : Expr} {st : CState} (h : (get' st)[e]? = some r) :
    (memoEI get' set' f d e).run st = .ok (r, st) := by
  simp only [memoEI, StateT.run_bind, StateT.run_get]
  simp [h]; rfl

theorem memoEI_miss {get' : CState → Std.HashMap Expr Expr} {set' : CState → Std.HashMap Expr Expr → CState}
    {f : Nat → Expr → CheckCM Expr} {d : Nat} {e r : Expr} {st st1 : CState} (h : (get' st)[e]? = none)
    (hf : (f d e).run st = .ok (r, st1)) :
    (memoEI get' set' f d e).run st = .ok (r, set' (set' st1 ∅) ((get' st1).insert e r)) := by
  simp only [memoEI, StateT.run_bind, StateT.run_get]
  simp [h, hf]; rfl

end Depfree
