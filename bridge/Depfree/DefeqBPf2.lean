import Depfree.DefeqBPf

/-! DEPFREE defeq pilot (FABLE), part 2: the lazy-delta loop. `e60_ok`: `e60` op 0 refines `defeqBodyI .verified`
on the whole pilot slice (`b` a sort): node equality, sort/sort by `q17`, and the loop quick → one `c40` unfolding →
`whnfCore true` (a `k48` call, by `k48_ok`) → quick … . ASSUMPTION `LIP` (stated below): the knot keeps the
level-memo invariant `LI`; `KR` does not carry it yet. `e60_knot`: the same at the knot's `defeq` on a `defeqC`
MISS (nk does not mirror `defeqC` yet, so a hit is not covered). -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Depfree
open ConLeche Cached

/-- quick, then the lazy-delta loop at budget `F`, then `K` -/
def TL (r : CoreFnsI) (fe : FEnv) (d : Nat) (K : LazyRes → CheckCM Bool) (F : Nat) (a b : Expr) : CheckCM Bool := do
  match ← quickDefEqI .verified r d a b with
  | some v => pure v
  | none => lazyDeltaReductionI .verified r fe d F a b >>= K

theorem ldr_step (r : CoreFnsI) (fe : FEnv) (d : Nat) (K : LazyRes → CheckCM Bool) (hK : ∀ v, K (.verdict v) = pure v)
    (F : Nat) (c : Name) (us : List Level) (w : Level) (cv : ConstantVal) (val : Expr) (hh : ReducibilityHint)
    (hf : fe.find? c = some (.defnInfo cv val hh)) (hl : us.length = cv.levelParams.length) :
    (lazyDeltaReductionI .verified r fe d (F + 1) (.const c us) (.sort w) >>= K) =
      (do match ← unfoldDefinitionI fe (.const c us) with
          | some a₂ => do let a₃ ← r.whnfCore true d a₂; TL r fe d K F a₃ (.sort w)
          | none => K (.unknown (.const c us) (.sort w))) := by
  simp [lazyDeltaReductionI, defeqOffsetI, Expr.isNatZero, Expr.isLit, Expr.natPred?, reduceNatI, lazyDeltaStepI,
    unfoldableHeadC, Expr.getAppFn, hf, hl, tryUnfoldProjAppI, Expr.headIsProj, deltaQuickI, TL]
  congr 1; funext x
  cases x with
  | none => simp
  | some a₂ =>
    simp only [bind_assoc]
    congr 1; funext a₃
    congr 1; funext q
    rcases q with _ | (_ | _) <;> simp [hK]

/-- the rest of `defeqBodyI` after the lazy-delta loop (CoreC, `defeqBodyI`'s last 8 lines) -/
def K0 (r : CoreFnsI) (fe : FEnv) (depth : Nat) : LazyRes → CheckCM Bool
  | .verdict v => pure v
  | .unknown a₁ b₁ => do
    if ← defeqProjPairI .verified r fe depth a₁ b₁ then pure true else
    if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
      defeqStuckI .verified r fe depth a₁ b₁ else
    let a₂ ← r.whnfCore false depth a₁
    let b₂ ← r.whnfCore false depth b₁
    if a₂ == a₁ && b₂ == b₁ then defeqStuckI .verified r fe depth a₁ b₁
    else r.defeq depth a₂ b₂

theorem nps (f : Name → Option ConstantInfo) (w : Level) : notProofFast f (.sort w) = true := by
  have : ¬ (PropWhen.never = PropWhen.ifAllZero []) := by intro h; cases h
  simp [notProofFast, proofPW, headProofPW, Expr.getAppFn, PropWhen.isProp, this]

theorem propIrrel_sort (r : CoreFnsI) (fe : FEnv) (d : Nat) (a : Expr) (w : Level) :
    propIrrelI r fe d a (.sort w) = pure false := by
  simp [propIrrelI, nps]

theorem quick_ns (r : CoreFnsI) (d : Nat) (a : Expr) (w : Level) (ha : ∀ u, a ≠ .sort u) :
    quickDefEqI .verified r d a (.sort w) = pure none := by
  cases a <;> first
    | exact absurd rfl (ha _)
    | simp [quickDefEqI]

theorem body_unfold (r : CoreFnsI) (fe : FEnv) (d : Nat) (a : Expr) (w : Level) (ha : ∀ u, a ≠ .sort u) :
    defeqBodyI .verified r fe d a (.sort w) = (do
      let a' ← r.whnfCore true d a
      let b' ← r.whnfCore true d (.sort w)
      TL r fe d (K0 r fe d) defeqLoopFuel a' b') := by
  have hab : a ≠ .sort w := ha w
  simp [defeqBodyI, hab, Expr.isBoolTrue, quick_ns r d a w ha, propIrrel_sort, TL]
  first
    | rfl
    | (congr 1; funext a'; congr 1; funext b'; congr 1; funext q; cases q <;> first | rfl | (simp; congr 1; funext z; cases z <;> simp [K0]))

theorem tl_sort (r : CoreFnsI) (fe : FEnv) (d : Nat) (K : LazyRes → CheckCM Bool) (F : Nat) (u w : Level)
    (st st' : CState) (b : Bool) (hne : u ≠ w) (h : (isEquivLM u w).run st = .ok (some b, st')) :
    (TL r fe d K F (.sort u) (.sort w)).run st = .ok (b, st') := by
  simp [TL, quickDefEqI, hne]
  rw [show StateT.run (isEquivLM u w) st = _ from h]
  rfl

theorem tl_refl (r : CoreFnsI) (fe : FEnv) (d : Nat) (K : LazyRes → CheckCM Bool) (F : Nat) (a : Expr) (st : CState) :
    (TL r fe d K F a a).run st = .ok (true, st) := by
  simp [TL, quickDefEqI]
  rfl

theorem fuel62d : (4611686018427387904 : UInt64).toNat = defeqLoopFuel := by unfold defeqLoopFuel; rfl

section
variable (nms : List Name) (lits : List Literal) (fe : FEnv) (cp : UInt64) (NN NM : Nat) (et cb : Buf)
  (vb : UInt64) (pt : Buf)

/-- as `ResD`, without the frame (a `k48` call's `Res` does not give one) -/
def ResL (a b : T5) (st : CState) (m : CheckCM Bool) : Prop :=
  b.2.2.2.2 ≠ U → ∃ st', m.run st = .ok (b.2.2.2.2 == 1, st') ∧ KR nms lits fe cp NN NM et cb vb pt b st' ∧
    (∃ L, b.2.1 = a.2.1 ++ L)

/-- what the loop ops 1–4 mean (`l`, `d`, `K` fixed): op word, budget `f`, `x`, `y`, the con-leche computation -/
inductive DC (l d : UInt64) (K : LazyRes → CheckCM Bool) (s : Buf) (v : UInt64) :
    UInt64 → UInt64 → UInt64 → UInt64 → CheckCM Bool → Prop
  | op1 {f x y : UInt64} {ea eb : Expr} : ExIn nms lits s v.toNat ea → ExIn nms lits s y.toNat eb →
      DC l d K s v 1 f x y ((Kn fe l).whnfCore true d.toNat eb >>= fun b' => TL (Kn fe l) fe d.toNat K f.toNat ea b')
  | op2 {f x y : UInt64} {ea eb : Expr} : ExIn nms lits s x.toNat ea → ExIn nms lits s v.toNat eb →
      DC l d K s v 2 f x y (TL (Kn fe l) fe d.toNat K f.toNat ea eb)
  | op3 {f x y : UInt64} {ea eb : Expr} : ExIn nms lits s v.toNat ea → ExIn nms lits s y.toNat eb →
      DC l d K s v 3 f x y (TL (Kn fe l) fe d.toNat K f.toNat ea eb)
  | op4 {f x y : UInt64} {ea eb : Expr} : ExIn nms lits s v.toNat ea → ExIn nms lits s y.toNat eb →
      DC l d K s v 4 f x y ((Kn fe l).whnfCore true d.toNat ea >>= fun a₃ => TL (Kn fe l) fe d.toNat K f.toNat a₃ eb)

/-- ASSUMED in this pilot (true of con-leche; `KR` does not carry `LI` yet, so `k48_ok` cannot give it):
the knot's `whnfCore` keeps the level-memo invariant -/
def LIP (l : UInt64) : Prop :=
  ∀ ch D e st x st', ((Kn fe l).whnfCore ch D e).run st = .ok (x, st') → LI st → LI st'
end

section
variable {nms : List Name} {lits : List Literal} {fe : FEnv} {cp : UInt64} {NN NM : Nat} {et cb : Buf}
  {vb : UInt64} {pt : Buf}

/-- `cval_ok` (KnotBPf3) with the level-memo invariant carried along -/
theorem cval_okL {a : T5} {st : CState} {c : Name} {us : List Level} {cv : ConstantVal} {val : Expr}
    {hh : ReducibilityHint} (hK : KR nms lits fe cp NN NM et cb vb pt a st) (hL : LI st)
    (hf : fe.find? c = some (.defnInfo cv val hh)) :
    ∃ st', (constValAtM fe c c us).run st = .ok (Expr.instLevelParams cv.levelParams us val, st') ∧
      KR nms lits fe cp NN NM et cb vb pt a st' ∧ LI st' := by
  have hcv := hK.cv
  simp only [constValAtM, StateT.run_bind]
  have e1 : (modifyGet (fun s : CState => (s.constValAt[(c, us)]?, s)) : CheckCM _).run st =
      .ok (st.constValAt[(c, us)]?, st) := rfl
  rw [e1]
  cases hhit : st.constValAt[(c, us)]? with
  | some i =>
    obtain ⟨cv', v', h', hf', hi⟩ := hcv c us i hhit
    rw [hf] at hf'; cases hf'
    refine ⟨st, ?_, hK, hL⟩
    simp only [hhit, hi]; rfl
  | none =>
    refine ⟨{ st with constValAt := st.constValAt.insert (c, us) (Expr.instLevelParams cv.levelParams us val) }, ?_,
      ⟨hK.aj, hK.env, hK.tab, hK.ic, ?_, hK.ct, hK.pj⟩, ⟨hL.lsimp, hL.eqv⟩⟩
    · simp only [hhit, hf]; rfl
    · intro n' us' i h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i heq; simp only [beq_iff_eq, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        simp at h'; exact ⟨cv, val, hh, hf, h'.symm⟩
      · exact hcv n' us' i h'

theorem e60_U (n : Nat) (op l f d x y : UInt64) (mt s ht : Buf) (na : UInt64) :
    e60 n et cb vb pt cp op l f d x y (mt, s, ht, na, U) = (mt, s, ht, na, U) := by
  cases n <;> simp [e60, U]

theorem resL_U {a : T5} {st : CState} {m : CheckCM Bool} {mt s ht : Buf} {na : UInt64} :
    ResL nms lits fe cp NN NM et cb vb pt a (mt, s, ht, na, 18446744073709551615) st m := fun h => absurd rfl h

/-- **the loop ops of `e60` refine con-leche's lazy-delta loop** (quick check, one `c40` unfolding per round,
`whnfCore true` through `k48`), for any continuation `K` that returns verdicts. -/
theorem e60_loop (hG : Glob nms lits) (hN1 : nms.length < 2 ^ 64 - 1) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat)
    (hcN : cp.toNat ≤ NM) (l d : UInt64) (K : LazyRes → CheckCM Bool) (hKv : ∀ v, K (.verdict v) = pure v)
    (hP : LIP fe l) :
    ∀ (n : Nat) (op f x y : UInt64) (mt s ht : Buf) (na v : UInt64) (st : CState) (m : CheckCM Bool),
      DC nms lits fe l d K s v op f x y m → KR nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v) st → LI st → v ≠ U →
      ResL nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v) (e60 n et cb vb pt cp op l f d x y (mt, s, ht, na, v)) st m := by
  intro n
  induction n with
  | zero => intro op f x y mt s ht na v st m hC hK hL hv; simp only [e60]; exact resL_U
  | succ n ih =>
    intro op f x y mt s ht na v st m hC hK hL hv
    have hs := s64 hK.aj
    cases hC with
    | @op1 _ _ _ ea eb hva hy =>
      simp (config := { decide := true }) only [e60, bU hv, Bool.false_eq_true, if_false, if_true]
      have h1 := k48_ok hG hN hc0 hcN 4294967296 0 1 l 0 d y 0 0 0 mt s ht na v st _ (.wcore (ch := true) hy) hK hv
      generalize k48 4294967296 et cb vb pt cp 0 1 l 0 d y 0 0 0 (mt, s, ht, na, v) = B at h1 ⊢
      obtain ⟨mt1, s1, ht1, na1, v1⟩ := B
      by_cases hv1 : v1 = U
      · subst hv1; rw [e60_U]; exact resL_U
      obtain ⟨e1, st1, r1, k1, ⟨L1, p1⟩, x1⟩ := h1 hv1
      simp only at p1 x1
      subst p1
      have := ih 2 f v 0 mt1 _ ht1 na1 v1 st1 _ (.op2 (hva.mono L1) x1) k1 (hP _ _ _ _ _ _ r1 hL) hv1
      intro hc
      obtain ⟨st2, r2, k2, ⟨L2, p2⟩⟩ := this hc
      exact ⟨st2, by rw [run_bind r1]; exact r2, k2, ⟨L1 ++ L2, by rw [p2]; simp⟩⟩
    | @op2 _ _ _ ea eb hxa hvb =>
      simp (config := { decide := true }) only [e60, bU hv, Bool.false_eq_true, if_false, if_true]
      exact ih 3 f 0 v mt s ht na x st _ (.op3 hxa hvb) hK.setv hL (node_ne_U hK.aj hxa)
    | @op4 _ _ _ ea eb hva hy =>
      simp (config := { decide := true }) only [e60, bU hv, Bool.false_eq_true, if_false, if_true]
      have h1 := k48_ok hG hN hc0 hcN 4294967296 0 1 l 0 d v 0 0 0 mt s ht na v st _ (.wcore (ch := true) hva) hK hv
      generalize k48 4294967296 et cb vb pt cp 0 1 l 0 d v 0 0 0 (mt, s, ht, na, v) = B at h1 ⊢
      obtain ⟨mt1, s1, ht1, na1, v1⟩ := B
      by_cases hv1 : v1 = U
      · subst hv1; rw [e60_U]; exact resL_U
      obtain ⟨e1, st1, r1, k1, ⟨L1, p1⟩, x1⟩ := h1 hv1
      simp only at p1 x1
      subst p1
      have := ih 3 f 0 y mt1 _ ht1 na1 v1 st1 _ (.op3 x1 (hy.mono L1)) k1 (hP _ _ _ _ _ _ r1 hL) hv1
      intro hc
      obtain ⟨st2, r2, k2, ⟨L2, p2⟩⟩ := this hc
      exact ⟨st2, by rw [run_bind r1]; exact r2, k2, ⟨L1 ++ L2, by rw [p2]; simp⟩⟩
    | @op3 _ _ _ ea eb hva hy =>
      simp (config := { decide := true }) only [e60, bU hv, Bool.false_eq_true, if_false, if_true]
      by_cases hvy : v = y
      · subst hvy
        have := ExIn_det hva hy; subst this
        simp only [beq_self_eq_true, if_true]
        intro _
        exact ⟨st, by rw [tl_refl]; rfl, hK.setv, [], by simp⟩
      simp only [ne_of_beq_false hvy, Bool.false_eq_true, if_false]
      by_cases hy7 : bget s (3 * y) = 7
      case neg => simp only [ne_of_beq_false hy7, Bool.false_eq_true, if_false]; exact resL_U
      simp (config := { decide := true }) only [hy7, if_true]
      obtain ⟨w, rfl⟩ := tag_sort (by rw [← rdX_tag hy hs]; exact hy7)
      by_cases hv7 : bget s (3 * v) = 7
      · simp (config := { decide := true }) only [hv7, if_true]
        obtain ⟨u, rfl⟩ := tag_sort (by rw [← rdX_tag hva hs]; exact hv7)
        have hne : u ≠ w := by intro h; subst h; exact hvy (node_inj hG hK.aj hva hy)
        by_cases g : bsize s < 4294967296
        case neg => simp only [g, if_false]; exact resL_U
        have h32 : s.length < 4294967296 := bsize_lt hs g
        simp only [g, if_true, b17_id h32]
        unfold ResL; dsimp only
        intro hU
        have hq17 := q17_sound (x := bget s (3 * v + 1)) (y := bget s (3 * y + 1)) hK.aj.len.1 (show s.length < 2 ^ 41 by omega) hG.inj hN1
          (rdX_sort hva hs) (rdX_sort hy hs) hU
        obtain ⟨st', hr, hf⟩ := isEquivLM_ok hL u w
        rw [hq17] at hr
        exact ⟨st', tl_sort _ fe d.toNat K _ u w st st' _ hne hr, (hK.frame hf).setv, [], by simp⟩
      simp only [ne_of_beq_false hv7, Bool.false_eq_true, if_false]
      by_cases hv8 : bget s (3 * v) = 8
      case neg => simp only [ne_of_beq_false hv8, Bool.false_eq_true, if_false]; exact resL_U
      simp (config := { decide := true }) only [hv8, if_true]
      obtain ⟨c, us, rfl⟩ := tag_const (by rw [← rdX_tag hva hs]; exact hv8)
      obtain ⟨hname, hls⟩ := rdX_const hva hs
      by_cases hf0 : f = 0
      · subst hf0; simp only [beq_self_eq_true, if_true]; exact resL_U
      simp only [bZ hf0, Bool.false_eq_true, if_false]
      generalize ho : f38 et cb vb (bget s (3 * v + 1)) = o
      by_cases ho0 : o = 0
      · subst ho0; simp only [beq_self_eq_true, if_true]; exact resL_U
      simp only [bZ ho0, Bool.false_eq_true, if_false]
      generalize hln : l47 4294967296 s (bget s (3 * v + 2)) 0 = ln
      by_cases hlnU : ln = 18446744073709551615
      · subst hlnU; simp only [beq_self_eq_true, if_true]; exact resL_U
      simp only [ne_of_beq_false hlnU, Bool.false_eq_true, if_false]
      by_cases h1 : bget cb o = 1
      case neg => simp only [ne_of_beq_false h1, Bool.false_eq_true, if_false]; exact resL_U
      simp (config := { decide := true }) only [h1, if_true]
      by_cases heq : ln = bget cb (o + 2)
      case neg => simp only [ne_of_beq_false heq, Bool.false_eq_true, if_false]; exact resL_U
      simp only [heq, beq_self_eq_true, if_true]
      generalize hR : c40 et cb vb s ht na cp (bget s (3 * v + 1)) (bget s (3 * v + 2)) = R
      obtain ⟨s', ht', na', v'⟩ := R
      by_cases hvU : v' = U
      · subst hvU; rw [e60_U]; exact resL_U
      obtain ⟨cv, val, hh, t, hF, hpre, hA', hX⟩ := c40_ok hK.env hG.inj hG.nl hK.aj hname hls hR hvU
      simp only at hpre hA' hX
      have hhd := (f38_hd hK.env hname hF).2
      rw [ho] at hhd
      have hbd := hhd.bd
      have hnp : (bget cb (o + 2)).toNat = cv.levelParams.length := by
        rw [show (o + 2 : UInt64) = o + UInt64.ofNat 2 from rfl,
          rd_off (by simp [ConstantInfo.toConstantVal] at hbd; have := hK.env.lc; omega)]
        exact hhd.np
      obtain ⟨hln1, hlt⟩ := l47_run hs 4294967296 _ 0 us hls (by rw [hln]; simpa [U] using hlnU)
      rw [hln] at hln1
      have hlen : us.length = cv.levelParams.length := by
        have : ln.toNat = us.length := by rw [hln1]; simp; omega
        rw [← this, heq, hnp]
      obtain ⟨F, hF1, hF2⟩ := lvl_pred hf0
      obtain ⟨st', rc, kc, hL2⟩ := cval_okL (us := us) hK hL hF
      have hK2 : KR nms lits fe cp NN NM et cb vb pt (mt, s', ht', na', v') st' := kc.grow hA' hpre
      rw [← Expr.instLevelParams_spec] at hX
      have := ih 4 (f - 1) 0 y mt s' ht' na' v' st' _ (.op4 hX (by rw [hpre]; exact hy.mono t)) hK2 hL2 hvU
      intro hc
      obtain ⟨st2, r2, k2, ⟨L3, p3⟩⟩ := this hc
      refine ⟨st2, ?_, k2, ⟨t ++ L3, by rw [p3, hpre]; simp⟩⟩
      have hns : ∀ u', (Expr.const c us) ≠ .sort u' := by intro u' h; cases h
      rw [show TL (Kn fe l) fe d.toNat K f.toNat (.const c us) (.sort w) =
        (lazyDeltaReductionI .verified (Kn fe l) fe d.toNat (F + 1) (.const c us) (.sort w) >>= K) from by
          simp [TL, quick_ns _ _ _ _ hns, hF1]]
      rw [ldr_step _ fe _ K hKv F c us w cv val hh hF hlen]
      rw [run_bind (unf_some (e := .const c us) rfl hF hlen rc)]
      rw [hF2] at r2
      exact r2

/-- **`e60` refines `defeqBodyI .verified` on the pilot slice**: whenever nk answers (`≠ U`), con-leche's defeq
body, run against the knot record of level `l`, succeeds with the verdict `answer == 1`; the states stay related
and the arena only grew. `f` is the lazy-delta budget (`defeqLoopFuel`, as data). -/
theorem e60_ok (hG : Glob nms lits) (hN1 : nms.length < 2 ^ 64 - 1) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat)
    (hcN : cp.toNat ≤ NM) (l d : UInt64) (hP : LIP fe l) (n : Nat) (x y : UInt64) (mt s ht : Buf) (na v : UInt64)
    (st : CState) (ea eb : Expr) (hx : ExIn nms lits s x.toNat ea) (hy : ExIn nms lits s y.toNat eb)
    (hK : KR nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v) st) (hL : LI st) (hv : v ≠ U) :
    ResL nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v)
      (e60 (n + 1) et cb vb pt cp 0 l 4611686018427387904 d x y (mt, s, ht, na, v)) st
      (defeqBodyI .verified (Kn fe l) fe d.toNat ea eb) := by
  have hs := s64 hK.aj
  by_cases hq : x = y ∨ bget s (3 * x) = 7
  · intro hc
    obtain ⟨st', r1, k1, -, g1⟩ := e60_quick hG hN1 (Kn fe l) n l 4611686018427387904 d x y mt s ht na v st ea eb hx hy hK hL hv hq hc
    exact ⟨st', r1, k1, g1⟩
  have hxy : x ≠ y := fun h => hq (.inl h)
  have hx7 : bget s (3 * x) ≠ 7 := fun h => hq (.inr h)
  simp (config := { decide := true }) only [e60, bU hv, Bool.false_eq_true, if_false, if_true]
  simp only [ne_of_beq_false hxy, Bool.false_eq_true, if_false]
  by_cases hy7 : bget s (3 * y) = 7
  case neg => simp only [ne_of_beq_false hy7, Bool.false_eq_true, if_false]; exact resL_U
  simp (config := { decide := true }) only [hy7, if_true, ne_of_beq_false hx7, Bool.false_eq_true, if_false]
  obtain ⟨w, rfl⟩ := tag_sort (by rw [← rdX_tag hy hs]; exact hy7)
  have ha : ∀ u, ea ≠ .sort u := by
    intro u h; subst h; exact hx7 (by rw [rdX_tag hx hs]; rfl)
  have hxU := node_ne_U hK.aj hx
  have h1 := k48_ok hG hN hc0 hcN 4294967296 0 1 l 0 d x 0 0 0 mt s ht na x st _ (.wcore (ch := true) hx) hK.setv hxU
  generalize k48 4294967296 et cb vb pt cp 0 1 l 0 d x 0 0 0 (mt, s, ht, na, x) = B at h1 ⊢
  obtain ⟨mt1, s1, ht1, na1, v1⟩ := B
  by_cases hv1 : v1 = U
  · subst hv1; rw [e60_U]; exact resL_U
  obtain ⟨e1, st1, r1, k1, ⟨L1, p1⟩, x1⟩ := h1 hv1
  simp only at p1 x1
  subst p1
  have := e60_loop hG hN1 hN hc0 hcN l d (K0 (Kn fe l) fe d.toNat) (fun _ => rfl) hP n 1 4611686018427387904 0 y mt1 _
    ht1 na1 v1 st1 _ (.op1 x1 (hy.mono L1)) k1 (hP _ _ _ _ _ _ r1 hL) hv1
  intro hc
  obtain ⟨st2, r2, k2, ⟨L2, p2⟩⟩ := this hc
  refine ⟨st2, ?_, k2, ⟨L1 ++ L2, by rw [p2]; simp⟩⟩
  rw [body_unfold _ _ _ _ _ ha, run_bind r1, ← fuel62d]
  exact r2

/-- the knot's `defeq` at level `L + 1` on a `defeqC` MISS: the body against level `L`, then the memo insert
(`memoBI`). nk does not mirror `defeqC` yet, so a hit is not covered. -/
theorem defeq_miss {L d : Nat} {a b : Expr} {r : Bool} {st st1 : CState} (h : st.defeqC[(a, b)]? = none)
    (hf : (defeqBodyI .verified (coreKnotI .verified fe L) fe d a b).run st = .ok (r, st1)) :
    ((coreKnotI .verified fe (L + 1)).defeq d a b).run st =
      .ok (r, { st1 with defeqC := st1.defeqC.insert (a, b) r }) := by
  simp only [coreKnotI, memoBI, StateT.run_bind, StateT.run_get]
  simp [h, hf]; rfl

/-- **at the knot**: on a `defeqC` miss, any answer of `e60` is the verdict of con-leche's
`(coreKnotI .verified fe (l + 1)).defeq`, and the states stay related. -/
theorem e60_knot (hG : Glob nms lits) (hN1 : nms.length < 2 ^ 64 - 1) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat)
    (hcN : cp.toNat ≤ NM) (l d : UInt64) (hP : LIP fe l) (n : Nat) (x y : UInt64) (mt s ht : Buf) (na v : UInt64)
    (st : CState) (ea eb : Expr) (hx : ExIn nms lits s x.toNat ea) (hy : ExIn nms lits s y.toNat eb)
    (hK : KR nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v) st) (hL : LI st) (hv : v ≠ U)
    (hm : st.defeqC[(ea, eb)]? = none) :
    ResL nms lits fe cp NN NM et cb vb pt (mt, s, ht, na, v)
      (e60 (n + 1) et cb vb pt cp 0 l 4611686018427387904 d x y (mt, s, ht, na, v)) st
      ((coreKnotI .verified fe (l.toNat + 1)).defeq d.toNat ea eb) := by
  intro hc
  obtain ⟨st1, r1, k1, g1⟩ := e60_ok hG hN1 hN hc0 hcN l d hP n x y mt s ht na v st ea eb hx hy hK hL hv hc
  exact ⟨_, defeq_miss hm r1, k1.frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, g1⟩
end

end Depfree
