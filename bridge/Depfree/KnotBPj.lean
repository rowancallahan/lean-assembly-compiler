import Depfree.KnotBPf2

/-! DEPFREE M3c (B): the PROJ op (11) of `k48`, the stuck paths of `reduceProjCoreI`.

`k48_proj`: op 11 makes no knot call, so its claim is proved here, outside `k48_ok`'s induction. nk returns the
proj node `x` itself exactly on paths where con-leche's `reduceProjCoreI` returns `none` without touching the
state: no table entry for `(sn, i)`; the scrutinee's head is not a constant; or one of the three cheap guards is
false (head = the entry's ctor, argument count = `numParams + numFields`, level count = the table's). Every other
path is `U`. -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Depfree
open ConLeche Cached

abbrev Kn (fe : FEnv) (l : UInt64) : CoreFnsI := coreKnotI .verified fe l.toNat

/-- the `cheap` flag as nk's word `q` -/
def cw (b : Bool) : UInt64 := if b then 1 else 0

/-- the rest of the `proj` step after the scrutinee's normalization (op 11) -/
def PJ (fe : FEnv) (l d : UInt64) (k : Expr → CheckCM Expr) (sn : Name) (i : Nat) (e c : Expr) : CheckCM Expr := do
  match ← reduceProjCoreI .verified (Kn fe l) fe d.toNat sn i c with
  | some m' => k m'
  | none => pure e

/-! ## con-leche side: when `reduceProjCoreI` is stuck -/

/-- the stuck condition nk decides -/
def PStuck (fe : FEnv) (sn : Name) (i : Nat) (c : Expr) : Prop :=
  fe.findProj? sn i = none ∨ ∃ en, fe.findProj? sn i = some en ∧
    ((∀ k us, c.getAppFn ≠ .const k us) ∨ ∃ k us, c.getAppFn = .const k us ∧
      (k ≠ en.ctor ∨ c.getAppArgs.length ≠ en.numParams + en.numFields ∨ us.length ≠ en.levelParams.length))

theorem argsAccP : ∀ (e : Expr) (acc : List Expr), Expr.getAppArgsAccC e acc = e.getAppArgs ++ acc
  | .app f a, acc => by
    rw [show Expr.getAppArgsAccC (.app f a) acc = Expr.getAppArgsAccC f (a :: acc) from rfl, argsAccP f]
    simp [Expr.getAppArgs]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _ | .forallE _ _ _, _ | .letE _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => by simp [Expr.getAppArgsAccC, Expr.getAppArgs]

theorem argsCP (e : Expr) : Expr.getAppArgsC e = e.getAppArgs := by simp [Expr.getAppArgsC, argsAccP]

theorem rp_none {r : CoreFnsI} {fe : FEnv} {d : Nat} {sn : Name} {i : Nat} {c : Expr} {st : CState}
    (hl : ∀ l, c ≠ .lit l) (h : PStuck fe sn i c) :
    (reduceProjCoreI .verified r fe d sn i c).run st = .ok (none, st) := by
  have hp : projLitToCtorI r fe d c = pure c := by
    cases c <;> simp only [projLitToCtorI]
    rename_i l; exact absurd rfl (hl l)
  simp only [reduceProjCoreI, hp, pure_bind]
  rcases h with h | ⟨en, hen, h | ⟨k, us, hk, h⟩⟩
  · simp only [h]; rfl
  · simp only [hen]
    rfl
  · simp only [hen, hk, pure_bind, argsCP]
    rw [if_neg]
    · rfl
    · intro ⟨h1, h2, h3, h4, h5⟩
      rcases h with h | h | h
      · exact h (by simpa using h1)
      · exact h h3
      · exact h h4

theorem pj_stuck {fe : FEnv} {l d : UInt64} {k : Expr → CheckCM Expr} {sn : Name} {i : Nat} {e c : Expr}
    {st : CState} (hl : ∀ l, c ≠ .lit l) (h : PStuck fe sn i c) :
    (PJ fe l d k sn i e c).run st = .ok (e, st) := by
  simp only [PJ, StateT.run_bind, rp_none (st := st) hl h]; rfl

/-! ## nk side -/

section
variable {nms : List Name} {lits : List Literal}

theorem proj_q {s : Buf} {x : UInt64} {sn : Name} {i : Nat} {pe : Expr}
    (hx : ExIn nms lits s x.toNat (.proj sn i pe)) (hs : s.length < 2 ^ 64) :
    nms[(bget s (3 * bget s (3 * x + 2) + 1)).toNat]? = some sn ∧ (bget s (3 * bget s (3 * x + 2) + 2)).toNat = i := by
  obtain ⟨h1, h2⟩ := hx
  have hlt : w s (3 * x.toNat + 2) < x.toNat := by cases h1; assumption
  have r := rdh h2 hs hlt
  rw [r.1, r.2]
  cases h1 with
  | proj _ _ _ _ h4 _ => exact ⟨h4, rfl⟩

theorem const_q {s : Buf} {h : UInt64} {kn : Name} {us : List Level}
    (hx : ExIn nms lits s h.toNat (.const kn us)) (hs : s.length < 2 ^ 64) :
    nms[(bget s (3 * h + 1)).toNat]? = some kn ∧ LsIn nms s (bget s (3 * h + 2)).toNat us := by
  have r := rdx hx.2 hs
  rw [r.2.1, r.2.2]
  obtain ⟨h1, h2⟩ := hx
  cases h1 with
  | const _ h4 h5 h6 => exact ⟨h4, h6, by omega⟩

theorem tag_const {e : Expr} (h : tagX e = 8) : ∃ k us, e = .const k us := by
  cases e <;> simp [tagX] at h
  exact ⟨_, _, rfl⟩

theorem ne_of_beq_false' {a b : UInt64} (h : a ≠ b) : (a == b) = false := by simpa using h

end

section
variable {nms : List Name} {lits : List Literal} {fe : FEnv} {cp : UInt64} {NN NM : Nat} {et cb : Buf}
  {vb : UInt64} {pt lk gw : Buf}

set_option maxHeartbeats 1000000 in
/-- **op 11**: nk's answer is the stuck value, or `U` -/
theorem k48_proj (hG : Glob nms lits) (n : Nat) {q l f d x y z w : UInt64} {mt s ht : Buf} {na v : UInt64}
    {st : CState} {k : Expr → CheckCM Expr} {sn : Name} {i : Nat} {pe c : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hv : v ≠ U)
    (hx : ExIn nms lits s x.toNat (.proj sn i pe)) (hc : ExIn nms lits s v.toNat c) :
    Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v)
      (k48 (n + 1) et cb vb pt lk gw cp 11 q l f d x y z w (mt, s, ht, na, v)) st (PJ fe l d k sn i (.proj sn i pe) c) := by
  have hA := hK.aj
  have hs : s.length < 2 ^ 64 := by have := hA.len'; simp only at this; omega
  have hret : PStuck fe sn i c → (∀ l, c ≠ .lit l) →
      Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) (mt, s, ht, na, x) st (PJ fe l d k sn i (.proj sn i pe) c) :=
    fun hst hl _ => ⟨_, st, pj_stuck hl hst, ⟨hK.aj, hK.env, hK.tab, hK.ic, hK.cv, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩, ⟨[], by simp⟩, hx⟩
  have hU : Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) (mt, s, ht, na, 18446744073709551615) st
      (PJ fe l d k sn i (.proj sn i pe) c) := fun h => absurd rfl h
  have hvU : (v == 18446744073709551615) = false := by simpa [U] using hv
  simp (config := { decide := true }) only [k48, hvU, Bool.false_eq_true, if_false, if_true]
  rw [rdX_tag hc hs]
  by_cases h17 : tagX c = 17
  · simp only [h17, beq_self_eq_true, if_true]; exact hU
  have hl : ∀ l, c ≠ .lit l := by rintro l rfl; exact h17 rfl
  simp only [ne_of_beq_false' h17, Bool.false_eq_true, if_false]
  obtain ⟨hT, hI⟩ := proj_q hx hs
  rcases p42_ok (i := bget s (3 * bget s (3 * x + 2) + 2)) hK.pj hK.env.lc hT with ⟨h0, hn⟩ | ⟨tbl, hF, hlt, hfp, hne, hHd⟩
  · simp only [h0, beq_self_eq_true, if_true]
    exact hret (.inl (by rw [findProj_eq, ← hI]; exact hn)) hl
  rw [hI] at hlt hfp
  generalize p42 pt cb vb (bget s (3 * bget s (3 * x + 2) + 1)) (bget s (3 * bget s (3 * x + 2) + 2)) = o at hne hHd ⊢
  have hO : (o == 0) = false := ne_of_beq_false' (by intro e; subst e; exact hne rfl)
  simp only [hO, Bool.false_eq_true, if_false]
  have hfp' : fe.findProj? sn i = some (tbl.entry i) := by rw [findProj_eq]; exact hfp
  generalize hh : h45 4294967296 s v = h
  by_cases hhU : h = 18446744073709551615
  · subst hhU; simp only [beq_self_eq_true, if_true]; exact hU
  simp only [ne_of_beq_false' hhU, Bool.false_eq_true, if_false]
  obtain ⟨hlen, hhx⟩ := h45_run hs 4294967296 v c hc (by rw [hh]; exact hhU)
  rw [hh] at hhx
  rw [rdX_tag hhx hs]
  by_cases h8 : tagX c.getAppFn ≠ 8
  · simp only [ne_of_beq_false' h8, Bool.false_eq_true, if_false]
    refine hret (.inr ⟨_, hfp', .inl ?_⟩) hl
    intro kn us he; rw [he] at h8; exact h8 rfl
  simp only [Decidable.not_not] at h8
  simp only [h8, beq_self_eq_true, if_true]
  obtain ⟨kn, us, hku⟩ := tag_const h8
  rw [hku] at hhx
  obtain ⟨hkn, hus⟩ := const_q hhx hs
  generalize hm : n47 4294967296 s v 0 = m
  generalize hln : l47 4294967296 s (bget s (3 * h + 2)) 0 = ln
  by_cases hmU : m = 18446744073709551615
  · subst hmU; simp only [beq_self_eq_true, if_true]; exact hU
  by_cases hlU : ln = 18446744073709551615
  · subst hlU; simp only [ne_of_beq_false' hmU, beq_self_eq_true, Bool.false_eq_true, if_true, if_false]; exact hU
  simp only [ne_of_beq_false' hmU, ne_of_beq_false' hlU, Bool.false_eq_true, if_false]
  obtain ⟨-, hmv⟩ := n47_run hs 4294967296 v 0 c hc (by rw [hm]; exact hmU)
  obtain ⟨hlv, hul⟩ := l47_run hs 4294967296 _ 0 us hus (by rw [hln]; exact hlU)
  rw [hm] at hmv; rw [hln] at hlv
  have hmN : m.toNat = c.getAppArgs.length := by rw [hmv]; simp; omega
  have hlN : ln.toNat = us.length := by rw [hlv]; simp; omega
  -- the table record's fields
  have hlc := hK.env.lc
  have hbd := hHd.bd
  have hnp := hHd.np
  have hkf := hHd.kf
  simp only [ConstantInfo.toConstantVal, KdAt] at hbd hnp hkf
  obtain ⟨k0, k1, k2, -⟩ := hkf
  have e0 : (g40 cb o 0).toNat = tbl.numParams := by rw [g40_eq hlc hbd hnp (by decide)]; simpa using k0
  have e1 : nms[(g40 cb o 1).toNat]? = some tbl.ctor := by rw [g40_eq hlc hbd hnp (by decide)]; simpa using k1
  have e2 : (g40 cb o 2).toNat = tbl.numFields := by rw [g40_eq hlc hbd hnp (by decide)]; simpa using k2
  have e3 : (bget cb (o + 2)).toNat = tbl.levelParams.length := by
    have h2 := rd_off (cb := cb) (o := o) (k := 2) (by omega)
    rw [← hnp]; simpa using h2
  by_cases hid : bget s (3 * h + 1) = g40 cb o 1
  · simp only [hid, beq_self_eq_true, if_true]
    by_cases hlt0 : m < g40 cb o 0
    · simp only [hlt0, if_true]
      refine hret (.inr ⟨_, hfp', .inr ⟨kn, us, hku, .inr (.inl ?_)⟩⟩) hl
      simp only [ProjTable.entry]; rw [UInt64.lt_iff_toNat_lt, hmN, e0] at hlt0; omega
    · simp only [hlt0, if_false]
      have hle : g40 cb o 0 ≤ m := by
        rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hlt0; omega
      by_cases hsub : m - g40 cb o 0 = g40 cb o 2
      · simp only [hsub, beq_self_eq_true, if_true]
        by_cases hll : ln = bget cb (o + 2)
        · simp only [hll, beq_self_eq_true, if_true]; exact hU
        · simp only [ne_of_beq_false' hll, Bool.false_eq_true, if_false]
          refine hret (.inr ⟨_, hfp', .inr ⟨kn, us, hku, .inr (.inr ?_)⟩⟩) hl
          simp only [ProjTable.entry]; intro hq; apply hll; apply UInt64.toNat_inj.mp; rw [hlN, e3, hq]
      · simp only [ne_of_beq_false' hsub, Bool.false_eq_true, if_false]
        refine hret (.inr ⟨_, hfp', .inr ⟨kn, us, hku, .inr (.inl ?_)⟩⟩) hl
        simp only [ProjTable.entry]; intro hq; apply hsub; apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ hle, hmN, e0, e2]; omega
  · simp only [ne_of_beq_false' hid, Bool.false_eq_true, if_false]
    refine hret (.inr ⟨_, hfp', .inr ⟨kn, us, hku, .inl ?_⟩⟩) hl
    simp only [ProjTable.entry]; intro hq; apply hid; subst hq
    exact UInt64.toNat_inj.mp (hG.inj _ _ _ hkn e1)

end

end Depfree
