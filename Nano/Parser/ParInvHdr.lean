/- Nano/Parser/ParInvHdr: def-header tasks 70 / 73 / 74 / 75 on box C's Rep (parser lead).  Generic `rep_cur`: the current
def row's fields +1..+4, +6 and `k` parameter codes appended at h[27] represent a new current row `cur'`. -/
import Nano.Parser.ParInvFinish
import Nano.Parser.ParInvNum
namespace ParInv
open C BufL ParSpec ParRun

/-- `rowRep_frame'` with agreement only on the row's own parameter cells -/
theorem rowRep_frame'' {h h' : Buf} {j : Nat} {d : DefR} (r : RowRep h j d)
    (c : ∀ k : UInt64, k.toNat < 8 → bget h' (d7 + 8 * j.toUInt64 + k) = bget h (d7 + 8 * j.toUInt64 + k))
    (cc : ∀ i : Nat, i < d.params.length → bget h' (d6 + bget h (d7 + 8 * j.toUInt64 + 5) + i.toUInt64) =
      bget h (d6 + bget h (d7 + 8 * j.toUInt64 + 5) + i.toUInt64))
    (et : TokAgree h h') (hn : (bget h 7).toNat < 2 ^ 32) (es : ShTabAgree h h') : RowRep h' j d := by
  have c0 := c 0 (by decide); simp only [UInt64.add_zero] at c0
  have a0 := r.name; have a1 := r.npw; have a2 := r.nni; have a3 := r.res; have a4 := r.loop; have a6 := r.nparams; have a5 := r.pfit; have ap := r.params
  refine {
    name := by rw [c0]; exact nameAt_frame et (by omega) a0, npw := by rw [c 1 (by decide)]; exact a1,
    nni := by rw [c 2 (by decide)]; exact a2, res := by rw [c 3 (by decide)]; exact a3.frame es,
    loop := by rw [c 4 (by decide)]; exact a4, nparams := by rw [c 6 (by decide)]; exact a6,
    pfit := by rw [c 5 (by decide)]; exact a5, params := fun i hi => ?_ }
  rw [c 5 (by decide), cc i hi]
  exact (ap i hi).frame es

/-- **current-row update**: Rep is kept when only the current row's fields +1..+4, +6, the parameter-code cells
[h27, h27 + k) and h[27] change and they represent `cur'` (same name and start, `k` more parameters) -/
theorem rep_cur {h h' ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (hD : inDefF fs = true) (cur' : DefR) (k : Nat)
    (hname : cur'.name = st.cur.name) (hpre : ∀ i (hi : i < st.cur.params.length), ∃ hi' : i < cur'.params.length, cur'.params[i] = st.cur.params[i])
    (hk : cur'.params.length = st.cur.params.length + k) (hJ : (bget h 27).toNat + k ≤ ly%npar)
    (ed : h'.drop ly%hsh = h.drop ly%hsh)
    (e : ∀ i : UInt64, i.toNat ≠ 27 →
      (i.toNat < 147520 + 8 * st.defs.length + 1 ∨ 147520 + 8 * st.defs.length + 7 ≤ i.toNat ∨ i.toNat = 147520 + 8 * st.defs.length + 5) →
      (i.toNat < ly%par + (bget h 27).toNat ∨ ly%par + (bget h 27).toNat + k ≤ i.toNat) → bget h' i = bget h i)
    (e27 : (bget h' 27).toNat = (bget h 27).toNat + k)
    (r1 : bget h' (d7 + 8 * st.defs.length.toUInt64 + 1) = cur'.npw.toUInt64)
    (r2 : (bget h' (d7 + 8 * st.defs.length.toUInt64 + 2)).toNat = cur'.nni)
    (r3 : ShOpt h' (bget h' (d7 + 8 * st.defs.length.toUInt64 + 3)) cur'.res)
    (r4 : (bget h' (d7 + 8 * st.defs.length.toUInt64 + 4)).toNat = cur'.kd)
    (r6 : (bget h' (d7 + 8 * st.defs.length.toUInt64 + 6)).toNat = cur'.params.length)
    (hc : ∀ i (hi : i < k), ShapeCode h' (bget h' (d6 + (bget h 27) + i.toUInt64)) (cur'.params[st.cur.params.length + i]'(by omega))) :
    Rep h' ts { st with cur := cur' } fs := by
  obtain ⟨hn, hlen, har⟩ := rep_bounds r
  have rD := r.defs
  rw [hD] at rD
  have d12 := rD.nDefs; have dle := rD.defsLe; have d27 := rD.pfreeLe; have drows := rD.row; have dcur := rD.curRow; have dz := rD.zeroAbove; have d0 := rD.pfreeZero; have dsr := rD.shRows; have dH := rD.hashRows
  simp only [ite_true] at dH
  simp only [ite_true] at dcur
  obtain ⟨⟨crow, cs⟩, dlt⟩ := dcur
  have c0 := crow.name; have c1 := crow.npw; have c2 := crow.nni; have c3 := crow.res; have c4 := crow.loop; have c6 := crow.nparams; have c5 := crow.pfit; have cc := crow.params
  have big : ∀ i : UInt64, ly%shp ≤ i.toNat → bget h' i = bget h i := fun i hi => e i (by omega) (by omega) (by omega)
  have low : ∀ i : UInt64, i.toNat < 147520 → i.toNat ≠ 27 → bget h' i = bget h i := fun i hi a => e i a (by omega) (by omega)
  have et : TokAgree h h' := ⟨low 7 (by decide) (by decide), fun i hi => big i (by omega)⟩
  have es : ShTabAgree h h' := fun i a _ => big i a
  have rowc : ∀ k' : UInt64, k'.toNat < 8 → (d7 + 8 * st.defs.length.toUInt64 + k').toNat = 147520 + 8 * st.defs.length + k'.toNat :=
    fun k' hk' => defCell _ dlt k' hk'
  have rc5 : (d7 + 8 * st.defs.length.toUInt64 + 5).toNat = 147520 + 8 * st.defs.length + 5 := rowc 5 (by decide)
  have rc0 : (d7 + 8 * st.defs.length.toUInt64 + 0).toNat = 147520 + 8 * st.defs.length := rowc 0 (by decide)
  have c5' : bget h' (d7 + 8 * st.defs.length.toUInt64 + 5) = bget h (d7 + 8 * st.defs.length.toUInt64 + 5) :=
    e _ (by rw [rc5]; omega) (Or.inr (Or.inr rc5)) (Or.inl (by rw [rc5]; omega))
  have c0' : bget h' (d7 + 8 * st.defs.length.toUInt64) = bget h (d7 + 8 * st.defs.length.toUInt64) := by
    have := e (d7 + 8 * st.defs.length.toUInt64 + 0) (by rw [rc0]; omega) (Or.inl (by rw [rc0]; omega))
      (Or.inl (by rw [rc0]; omega))
    simpa using this
  refine r.frame (K := fun i => (i.toNat ≠ 27) ∧ ((i.toNat < 147520 + 8 * st.defs.length + 1) ∨ (147520 + 8 * st.defs.length + 7 ≤ i.toNat) ∨ (i.toNat = 147520 + 8 * st.defs.length + 5)) ∧ ((i.toNat < ly%par + (bget h 27).toNat) ∨ (ly%par + (bget h 27).toNat + k ≤ i.toNat))) (fun i ⟨a, b, c⟩ => e i a b c) ed
    (defs := .inr (?_))
  show DefsRep h' { st with cur := cur' } (inDefF fs)
  rw [hD]
  refine {
    nDefs := by rw [low 12 (by decide) (by decide)]; exact d12, defsLe := dle, pfreeLe := by rw [e27]; omega,
    row := fun j hj => ?_, curRow := ?_, zeroAbove := fun j h1 h2 => ?_, pfreeZero := ?_, shRows := ?_, hashRows := ?_ }
  · have hj : j < st.defs.length := hj
    obtain ⟨rr, rs⟩ := drows j hj
    have a5 := rr.pfit
    refine ⟨rowRep_frame'' rr (fun k' hk' => e _ (by rw [defCell j (by omega) k' hk']; omega)
        (Or.inl (by rw [defCell j (by omega) k' hk']; omega)) (Or.inl (by rw [defCell j (by omega) k' hk']; omega)))
        (fun i (hi : i < (st.defs[j]'hj).params.length) => by
          have pc := parCell (bget h (d7 + 8 * j.toUInt64 + 5)) i (by omega)
          exact e _ (by rw [pc]; omega) (Or.inr (Or.inl (by rw [pc]; omega))) (Or.inl (by rw [pc]; omega))) et hn es, ?_⟩
    rw [e _ (by rw [defCell j (by omega) 5 (by decide)]; simp; omega) (Or.inl (by rw [defCell j (by omega) 5 (by decide)]; simp; omega))
      (Or.inl (by rw [defCell j (by omega) 5 (by decide)]; simp; omega)), e27]
    exact Nat.le_trans rs (Nat.le_add_right _ _)
  · simp only [ite_true]
    refine ⟨⟨{
      name := by rw [c0', hname]; exact nameAt_frame et (by omega) c0, npw := r1, nni := r2, res := r3, loop := r4, nparams := r6,
      pfit := by rw [c5', hk]; omega, params := fun i hi => ?_ }, ?_⟩, dlt⟩
    · have hi : i < cur'.params.length := hi
      rw [c5']
      by_cases hio : i < st.cur.params.length
      · obtain ⟨hi', heq⟩ := hpre i hio
        have pc := parCell (bget h (d7 + 8 * st.defs.length.toUInt64 + 5)) i (by omega)
        rw [heq, e _ (by rw [pc]; omega) (Or.inr (Or.inl (by rw [pc]; omega))) (Or.inl (by rw [pc]; omega))]
        exact (cc i hio).frame es
      · have hi2 : i - st.cur.params.length < k := by omega
        have := hc (i - st.cur.params.length) hi2
        have ea : d6 + bget h (d7 + 8 * st.defs.length.toUInt64 + 5) + i.toUInt64 =
            d6 + bget h 27 + (i - st.cur.params.length).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [parCell _ _ (by omega), parCell _ _ (by omega)]; omega
        rw [ea]
        have ei : st.cur.params.length + (i - st.cur.params.length) = i := by omega
        simp only [ei] at this
        exact this
    · rw [c5', hk, e27]; omega
  · have h1 : st.defs.length < j := h1
    exact fun k' hk' => by
      rw [e _ (by rw [defCell j h2 k' hk']; omega) (Or.inr (Or.inl (by rw [defCell j h2 k' hk']; omega)))
        (Or.inl (by rw [defCell j h2 k' hk']; omega))]
      exact dz j h1 h2 k' hk'
  · intro i hi1 hi2
    rw [e27] at hi1
    have eidx : (d6 + i.toUInt64).toNat = ly%par + i := by
      rw [UInt64.toNat_add]; simp [Nat.toUInt64, show (d6 : UInt64).toNat = ly%par from rfl]; omega
    rw [e _ (by rw [eidx]; omega) (Or.inr (Or.inl (by rw [eidx]; omega))) (Or.inr (by rw [eidx]; omega))]
    exact d0 i (by omega) hi2

  · refine ⟨by rw [low 26 (by decide) (by decide)]; exact dsr.1, fun k' h1 h2 => ?_, fun k' hk' => ?_⟩
    · rw [low 26 (by decide) (by decide)] at h1
      have ek : (d6 + d8 + 3 * k'.toUInt64).toNat = ly%shp + 3 * k' := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, show (d6 + d8 : UInt64).toNat = ly%shp from rfl]; simp; omega
      rw [big _ (by omega)]; exact dsr.2.1 k' h1 h2
    · rw [low 26 (by decide) (by decide)] at hk'
      obtain ⟨l, r, sa, sb, sw⟩ := dsr.2.2 k' hk'
      have cq : ∀ q : UInt64, q.toNat < 3 → bget h' (d6 + d8 + 3 * k'.toUInt64 + q) = bget h (d6 + d8 + 3 * k'.toUInt64 + q) :=
        fun q hq => big _ (by have := dsr.1; rw [shRowK k' (by omega) q hq]; omega)
      have cq0 := cq 0 (by decide); simp only [UInt64.add_zero] at cq0
      exact ⟨l, r, by rw [cq0]; exact sa.frame es, by rw [cq 1 (by decide)]; exact sb.frame es, by rw [cq 2 (by decide)]; exact sw⟩
  · -- the bucket chains: same names, cells untouched
    simp only [ite_true]
    have rn : ∀ (c : DefR), c.name = st.cur.name → (st.defs ++ [c]).map DefR.name = (rows st).map DefR.name :=
      fun c e => by simp [rows, e]
    rw [rn]
    · exact hashRep_frame (by simp [rows]; omega) dH (fun i a _ => big i (by omega)) (fun i hi => by
        have c7 := slot7Cell i hi
        by_cases q : i < st.defs.length
        · exact e _ (by rw [c7]; omega) (Or.inl (by rw [c7]; omega)) (Or.inl (by rw [c7]; omega))
        · exact e _ (by rw [c7]; omega) (Or.inr (Or.inl (by rw [c7]; omega))) (Or.inl (by rw [c7]; omega)))
    · exact hname

/-- core of task 70 on the popped heap -/
theorem plain_core {g ts : Buf} {st : St} {fs : List Frame} (R1 : Rep g ts st fs) (hfs : inDefF fs = true)
    {w : Sh} (hty : st.ty = some w) (a b : UInt64) (hs : bget (v134 g a b) 0 ≠ 0) :
    ∃ st', stepF .plainBody st = some ([.expr 0 0, .defEnd], st') ∧ Rep (v134 g a b) ts st' ([.expr 0 0, .defEnd] ++ fs) := by
  obtain ⟨hn, hlen, har⟩ := rep_bounds R1
  have rD := R1.defs
  rw [hfs] at rD
  have d12 := rD.nDefs; have dle := rD.defsLe; have d27 := rD.pfreeLe; have dcur := rD.curRow
  simp only [ite_true] at dcur
  obtain ⟨⟨crow, _⟩, dlt⟩ := dcur
  have c2 := crow.nni; have c6 := crow.nparams
  have hj : bget g 12 = st.defs.length.toUInt64 := by apply UInt64.toNat_inj.mp; rw [d12]; simp [Nat.toUInt64]; omega
  have r11 : bget g 11 = st.nx.toUInt64 := R1.nx
  have sw : ShapeCode g (bget g 25) w := R1.ty w hty
  unfold v134 at hs ⊢
  by_cases h4 : bget g 25 = 4
  · simp only [h4, beq_self_eq_true, ite_true] at hs; exact absurd (bget_bset_zero g) hs
  have hw : w ≠ .nt := fun e => by subst e; exact h4 sw.nt_code
  simp only [show (bget g 25 == 4) = false from by simpa using h4, Bool.false_eq_true, ite_false] at hs ⊢
  have rk : ∀ k : UInt64, k.toNat < 8 → (d7 + 8 * st.defs.length.toUInt64 + k).toNat = 147520 + 8 * st.defs.length + k.toNat :=
    fun k hk => defCell _ dlt k hk
  have f1 : ∀ (b : Buf) (v i : UInt64), i.toNat < 147520 → bget (bset b (d7 + 8 * st.defs.length.toUInt64 + 1) v) i = bget b i :=
    fun b v i hi => bget_bset_other _ _ _ _ (by rw [rk 1 (by decide)]; simp; omega)
  have f3 : ∀ (b : Buf) (v i : UInt64), i.toNat < 147520 → bget (bset b (d7 + 8 * st.defs.length.toUInt64 + 3) v) i = bget b i :=
    fun b v i hi => bget_bset_other _ _ _ _ (by rw [rk 3 (by decide)]; simp; omega)
  have f4 : ∀ (b : Buf) (v i : UInt64), i.toNat < 147520 → bget (bset b (d7 + 8 * st.defs.length.toUInt64 + 4) v) i = bget b i :=
    fun b v i hi => bget_bset_other _ _ _ _ (by rw [rk 4 (by decide)]; simp; omega)
  rw [hj] at hs ⊢
  simp (disch := decide) only [f1, f3, f4, hj, r11] at hs ⊢
  generalize hH : bset (bset (bset g (d7 + 8 * st.defs.length.toUInt64 + 1) st.nx.toUInt64)
    (d7 + 8 * st.defs.length.toUInt64 + 3) (bget g 25)) (d7 + 8 * st.defs.length.toUInt64 + 4) 0 = H at hs ⊢
  have eH : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 1 → i.toNat ≠ 147520 + 8 * st.defs.length + 3 →
      i.toNat ≠ 147520 + 8 * st.defs.length + 4 → bget H i = bget g i := by
    intro i a1 a3 a4; rw [← hH]
    rw [bget_bset_other _ _ _ _ (by rw [rk 4 (by decide)]; simp; omega), bget_bset_other _ _ _ _ (by rw [rk 3 (by decide)]; simp; omega),
      bget_bset_other _ _ _ _ (by rw [rk 1 (by decide)]; simp; omega)]
  have lH : H.length = g.length := by rw [← hH]; simp [length_bset]
  have g1 : bget H (d7 + 8 * st.defs.length.toUInt64 + 1) = st.nx.toUInt64 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 4 (by decide), rk 1 (by decide)]; simp), bget_bset_other _ _ _ _ (by rw [rk 3 (by decide), rk 1 (by decide)]; simp),
      bget_bset_eq _ _ _ _ rfl (by rw [rk 1 (by decide)]; simp; omega)]
  have g3 : bget H (d7 + 8 * st.defs.length.toUInt64 + 3) = bget g 25 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 4 (by decide), rk 3 (by decide)]; simp),
      bget_bset_eq _ _ _ _ rfl (by rw [rk 3 (by decide)]; simp [length_bset]; omega)]
  have g4 : bget H (d7 + 8 * st.defs.length.toUInt64 + 4) = 0 := by
    rw [← hH, bget_bset_eq _ _ _ _ rfl (by rw [rk 4 (by decide)]; simp [length_bset]; omega)]
  have k2 : bget H (d7 + 8 * st.defs.length.toUInt64 + 2) = bget g (d7 + 8 * st.defs.length.toUInt64 + 2) :=
    eH _ (by rw [rk 2 (by decide)]; simp) (by rw [rk 2 (by decide)]; simp) (by rw [rk 2 (by decide)]; simp)
  have k6 : bget H (d7 + 8 * st.defs.length.toUInt64 + 6) = bget g (d7 + 8 * st.defs.length.toUInt64 + 6) :=
    eH _ (by rw [rk 6 (by decide)]; simp) (by rw [rk 6 (by decide)]; simp) (by rw [rk 6 (by decide)]; simp)
  have es : ShTabAgree g H := fun i a _ => eH i (by omega) (by omega) (by omega)
  have RH := rep_cur (h' := H) R1 hfs { st.cur with npw := st.nx, res := some w, kd := 0 } 0 rfl (fun i hi => ⟨hi, rfl⟩) rfl
    (by omega) (by rw [← hH]; simp only [drop_bset0 _ _ _ (by rw [rk 4 (by decide)]; simp; omega), drop_bset0 _ _ _ (by rw [rk 3 (by decide)]; simp; omega),
      drop_bset0 _ _ _ (by rw [rk 1 (by decide)]; simp; omega)])
    (fun i _ c _ => eH i (by omega) (by omega) (by omega)) (by rw [eH 27 (by (try simp) <;> omega) (by (try simp) <;> omega) (by (try simp) <;> omega)]; rfl) g1
    (by rw [k2]; exact c2) (by rw [g3]; exact sw.frame es) (by rw [g4]; rfl) (by rw [k6]; exact c6) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have p3 : bget H 3 = bget g 3 := eH 3 (by (try simp) <;> omega) (by (try simp) <;> omega) (by (try simp) <;> omega)
  have hK : TokAt H (bget g 3) st.toks := by rw [← p3]; exact RH.toks
  have hT := RH.tokens
  rw [UInt64.add_zero] at hs ⊢
  by_cases ht : bget H (d11 + bget g 3) = 9
  · obtain ⟨rest, et, kr⟩ := tok_kw hK hT RH.tsLen ht (by decide) (by decide) (by decide)
    simp only [ht, beq_self_eq_true, ite_true] at hs ⊢
    have R2 := rep_cursor RH (bget g 3 + 1) kr
    have hs1 : bget (v1 (bset H 3 (bget g 3 + 1)) 80 0 0) 0 ≠ 0 := fun e => hs (v1_zero _ _ _ _ e)
    have R3 := rep_push .defEnd 0 0 R2 (by simp [inDefF, Frame.isDefs]) trivial (fun e => hs1 e)
    have R4 := rep_push (.expr 0 0) 0 0 R3 (by simp [inDefF, Frame.isDefs]) ⟨rfl, rfl⟩ hs
    refine ⟨_, ?_, R4⟩
    simp [stepF, hty, hw, et]
  · simp only [show (bget H (d11 + bget g 3) == 9) = false from by simpa using ht, Bool.false_eq_true, ite_false] at hs
    exact absurd (bget_bset_zero H) hs

/-- **task 70** (plain body `:= e`): the current row gets npw = nx, res = ty, kind 0; push defEnd, expr -/
theorem h_plainBody {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.plainBody :: fs)) (hfs : inDefF fs = true)
    {w : Sh} (hty : st.ty = some w) (hs : bget (step h) 0 ≠ 0) :
    ∃ st', stepF .plainBody st = some ([.expr 0 0, .defEnd], st') ∧ Rep (step h) ts st' ([.expr 0 0, .defEnd] ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  have ev : step h = v134 (bset h 5 fs.length.toUInt64) (taskAt h fs.length).a (taskAt h fs.length).b := by rw [E]; rfl
  rw [ev] at hs ⊢
  exact plain_core R1 hfs hty _ _ hs


theorem ShapeCode.ls_iff {h : Buf} {c : UInt64} {s : Sh} (r : ShapeCode h c s) : c = 3 ↔ s = .ls := by
  cases r with
  | uw => decide
  | bf => decide
  | ls => decide
  | nt => decide
  | pr h5 _ _ _ _ _ _ => constructor
                         · intro e; subst e; simp at h5
                         · intro e; cases e

/-- `v203` = "some parameter cell among the first `c` holds the List code 3" -/
theorem v203_eq (h : Buf) (s1 : UInt64) (ps : List Sh) (hs : s1.toNat + ps.length ≤ ly%npar)
    (hc : ∀ i (hi : i < ps.length), ShapeCode h (bget h (d6 + s1 + i.toUInt64)) (ps[i]'hi)) :
    ∀ c n, c ≤ ps.length → c ≤ n → v203 n h s1 c.toUInt64 = if hasLs ((ps.take c).map some) then 1 else 0 := by
  intro c
  induction c with
  | zero => intro n _ _; cases n <;> simp [v203, hasLs]
  | succ c ih =>
    intro n hc1 hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ne : ((c + 1).toUInt64 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg UInt64.toNat e; simp at this; omega
    have ec : (c + 1).toUInt64 - 1 = c.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
    have ei : d6 + s1 + (c + 1).toUInt64 - 1 = d6 + s1 + c.toUInt64 := by
      rw [← ec]; generalize (c + 1).toUInt64 = x; simp only [UInt64.sub_eq_add_neg, UInt64.add_assoc]
    have ht : (ps.take (c + 1)).map some = (ps.take c).map some ++ [some (ps[c]'(by omega))] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append]; rfl
    have hl := (hc c (by omega)).ls_iff
    simp only [v203, ne, Bool.false_eq_true, ite_false, ei, ht, hasLs, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    by_cases e3 : bget h (d6 + s1 + c.toUInt64) = 3
    · have := hl.mp e3; simp [e3, this]
    · have : ps[c]'(by omega) ≠ .ls := fun e => e3 (hl.mpr e)
      rw [ite_eq_right (by simpa using e3), ec, ih n (by omega) (by omega)]
      simp [hasLs, this]


/-- the core of tasks 73 and 74 (`v136`): on `→` the type is a parameter (the first List is the input: no slot, not counted), or the counter's `Nat`, whose
place goes to the row's kind; otherwise go to the arms (a counter and at least one state).  `hprev`: the cell before the cursor is the previous token's last word -/
theorem state_core {g ts : Buf} {st : St} {fs : List Frame} (R1 : Rep g ts st fs) (hfs : inDefF fs = true)
    {w : Sh} (hty : st.ty = some w) (hnni : st.cur.nni < 2 ^ 63) (hnpw20 : st.cur.npw < 2 ^ 20) (hty20 : cw st.ty < 2 ^ 20)
    (hprev : bget g (d11 + bget g 3 - 1) = 35 → prevTok st = some (.k 35)) (a b : UInt64) (hs : bget (v136 g a b) 0 ≠ 0) :
    ∃ k st', stateF st = some (k, st') ∧ Rep (v136 g a b) ts st' (k ++ fs) := by
  obtain ⟨hn, hlen, har⟩ := rep_bounds R1
  have hK : TokAt g (bget g 3) st.toks := R1.toks
  have hT := R1.tokens
  have sw : ShapeCode g (bget g 25) w := R1.ty w hty
  have rD := R1.defs
  rw [hfs] at rD
  have d12 := rD.nDefs; have dle := rD.defsLe; have d27 := rD.pfreeLe; have dcur := rD.curRow
  simp only [ite_true] at dcur
  obtain ⟨⟨crow, cs⟩, dlt⟩ := dcur
  have c1 := crow.npw; have c2 := crow.nni; have c3 := crow.res; have c4 := crow.loop; have c6 := crow.nparams; have c5 := crow.pfit; have cp := crow.params
  have hj : bget g 12 = st.defs.length.toUInt64 := by apply UInt64.toNat_inj.mp; rw [d12]; simp [Nat.toUInt64]; omega
  have rk : ∀ k : UInt64, k.toNat < 8 → (d7 + 8 * st.defs.length.toUInt64 + k).toNat = 147520 + 8 * st.defs.length + k.toNat :=
    fun k hk => defCell _ dlt k hk
  unfold v136 at hs ⊢
  simp only [hj] at hs ⊢
  by_cases t17 : ¬ bget g (d11 + bget g 3) = 17
  · simp only [show (bget g (d11 + bget g 3) == k42) = false from by simpa [k42] using t17, Bool.false_eq_true, ite_false] at hs ⊢
    by_cases k0' : bget g (d7 + 8 * st.defs.length.toUInt64 + 4) = 0
    · simp only [k0', beq_self_eq_true, ite_true] at hs; exact absurd (bget_bset_zero g) hs
    simp only [show (bget g (d7 + 8 * st.defs.length.toUInt64 + 4) == 0) = false from by simpa using k0', Bool.false_eq_true, ite_false] at hs ⊢
    have hkd : st.cur.kd ≠ 0 := fun e => k0' (by apply UInt64.toNat_inj.mp; rw [c4, e]; rfl)
    by_cases p1 : bget g (d7 + 8 * st.defs.length.toUInt64 + 6) = 1
    · simp only [p1, beq_self_eq_true, ite_true] at hs; exact absurd (bget_bset_zero g) hs
    simp only [show (bget g (d7 + 8 * st.defs.length.toUInt64 + 6) == 1) = false from by simpa using p1, Bool.false_eq_true,
      ite_false] at hs ⊢
    have R2 := rep_push .armsStart 0 0 R1 (by simp [inDefF, Frame.isDefs]) trivial hs
    refine ⟨[.armsStart], st, ?_, R2⟩
    have hl1 : st.cur.params.length ≠ 1 := fun e => p1 (by apply UInt64.toNat_inj.mp; rw [c6, e]; rfl)
    have nk : ∀ rest, st.toks ≠ .k 17 :: rest := fun rest e => t17 (by
      have := tok_cell_k hK e; apply UInt64.toNat_inj.mp; rw [this]; rfl)
    unfold stateF
    simp only [hty]
    (repeat' split) <;> first
      | rfl
      | exact absurd ‹st.cur.kd = 0› hkd
      | exact absurd ‹st.cur.params.length = 1› hl1
      | (rename_i heq _; exact absurd heq (nk _))
      | (rename_i heq _ _; exact absurd heq (nk _))
      | (rename_i heq _ _ _; exact absurd heq (nk _))
  have t17 : bget g (d11 + bget g 3) = 17 := Decidable.of_not_not t17
  simp only [show (bget g (d11 + bget g 3) == k42) = true from by simpa [k42] using t17, ite_true] at hs ⊢
  by_cases w4 : bget g 25 = 4
  · -- the counter's `Nat`
    simp only [w4, beq_self_eq_true, ite_true] at hs ⊢
    have wnt : w = .nt := by have := sw; rw [w4] at this; exact ShapeCode.det this .nt
    subst wnt
    by_cases k0' : ¬ bget g (d7 + 8 * st.defs.length.toUInt64 + 4) = 0
    · simp only [show (bget g (d7 + 8 * st.defs.length.toUInt64 + 4) == 0) = false from by simpa using k0', Bool.false_eq_true, ite_false] at hs
      exact absurd (bget_bset_zero g) hs
    have k0' : bget g (d7 + 8 * st.defs.length.toUInt64 + 4) = 0 := Decidable.of_not_not k0'
    simp only [k0', beq_self_eq_true, ite_true] at hs ⊢
    by_cases t35 : ¬ bget g (d11 + bget g 3 - 1) = 35
    · simp only [show (bget g (d11 + bget g 3 - 1) == 35) = false from by simpa using t35, Bool.false_eq_true, ite_false] at hs
      exact absurd (bget_bset_zero g) hs
    have t35 : bget g (d11 + bget g 3 - 1) = 35 := Decidable.of_not_not t35
    simp only [t35, beq_self_eq_true, ite_true] at hs ⊢
    have hkd : st.cur.kd = 0 := by rw [← c4, k0']; rfl
    generalize hH : bset g (d7 + 8 * st.defs.length.toUInt64 + 4) (bget g (d7 + 8 * st.defs.length.toUInt64 + 6)) = H at hs ⊢
    have e1 : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 4 → bget H i = bget g i := fun i hi => by
      rw [← hH]; exact bget_bset_other _ _ _ _ (by rw [rk 4 (by decide)]; (try simp) <;> omega)
    have q4 : bget H (d7 + 8 * st.defs.length.toUInt64 + 4) = bget g (d7 + 8 * st.defs.length.toUInt64 + 6) := by
      rw [← hH, bget_bset_eq _ _ _ _ rfl (by rw [rk 4 (by decide)]; (try simp) <;> omega)]
    have RA := rep_cur (h' := H) R1 hfs { st.cur with kd := st.cur.params.length } 0 rfl (fun i hi => ⟨hi, rfl⟩) rfl (by omega)
      (by rw [← hH]; exact drop_bset0 _ _ _ (by rw [rk 4 (by decide)]; (try simp) <;> omega))
      (fun i a b c => e1 i (by omega)) (by rw [e1 27 (by (try simp) <;> omega)]; rfl)
      (by rw [e1 _ (by rw [rk 1 (by decide)]; (try simp) <;> omega)]; exact c1) (by rw [e1 _ (by rw [rk 2 (by decide)]; (try simp) <;> omega)]; exact c2)
      (by rw [e1 _ (by rw [rk 3 (by decide)]; (try simp) <;> omega)]; exact c3.frame (fun i a _ => e1 i (by omega)))
      (by rw [q4]; exact c6) (by rw [e1 _ (by rw [rk 6 (by decide)]; (try simp) <;> omega)]; exact c6)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    have it : (d11 + bget g 3).toNat = ly%tok + (bget g 3).toNat := by
      have := hK.le
      rw [UInt64.toNat_add, show d11.toNat = ly%tok from rfl]; omega
    have p3 : bget H 3 = bget g 3 := e1 3 (by (try simp) <;> omega)
    have pt : bget H (d11 + bget g 3) = 17 := by rw [e1 _ (by rw [it]; omega), t17]
    have hKH : TokAt H (bget g 3) st.toks := by rw [← p3]; exact RA.toks
    obtain ⟨rest, et, kr⟩ := tok_kw hKH RA.tokens RA.tsLen pt (by decide) (by decide) (by decide)
    have R3 := rep_cursor RA (bget g 3 + 1) kr
    have hs1 : bget (v1 (bset H 3 (bget g 3 + 1)) 74 0 0) 0 ≠ 0 := fun e => hs (v1_zero _ _ _ _ e)
    have R4 := rep_push .stateTy 0 0 R3 (by simp [inDefF, Frame.isDefs]) trivial hs1
    have R5 := rep_push .tyAtom 0 0 R4 (by simp [inDefF, Frame.isDefs]) trivial hs
    refine ⟨[.tyAtom, .stateTy], _, ?_, R5⟩
    simp only [show (17 : UInt64).toNat = 17 from rfl] at et
    simp [stateF, et, hty, hkd, hprev t35]
  simp only [show (bget g 25 == 4) = false from by simpa using w4, Bool.false_eq_true, ite_false] at hs ⊢
  have hw : w ≠ .nt := fun e => by subst e; exact w4 sw.nt_code
  -- the input flag
  have hc1 : bget g 27 - bget g (d7 + 8 * st.defs.length.toUInt64 + 5) = st.cur.params.length.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      show st.cur.params.length.toUInt64.toNat = st.cur.params.length from by simp; omega]; omega
  have hn1 : (if ((if (bget g 25 == 3) = true then v203 16777216 g (bget g (d7 + 8 * st.defs.length.toUInt64 + 5))
        (bget g 27 - bget g (d7 + 8 * st.defs.length.toUInt64 + 5)) else 1) == 0) = true then k1 else k0) =
      b01 (w == .ls && !(hasLs (st.cur.params.map some))) := by
    rw [hc1, v203_eq g _ st.cur.params (by omega) cp _ _ (Nat.le_refl _) (by omega), List.take_length]
    by_cases wl : w = .ls
    · have := sw.ls_iff.mpr wl
      subst wl
      cases hl : hasLs (st.cur.params.map some) <;> simp [this, b01, k0, k1]
    · have : ¬ bget g 25 = 3 := fun e => wl (sw.ls_iff.mp e)
      have wb : (w == .ls) = false := by simpa using wl
      simp [this, wb, b01, k0]
  generalize hn1' : (w == .ls && !(hasLs (st.cur.params.map some))) = n1 at hn1
  simp only [hn1] at hs ⊢
  have e9 : v9 g (bget g 25) = bset g 31 w.width.toUInt64 := by unfold v9; rw [v9_cw (o := some w) sw]; rfl
  rw [e9] at hs ⊢
  have rz : bget (bset g 31 w.width.toUInt64) 31 = w.width.toUInt64 := bget_bset_eq _ _ _ _ rfl (by simp; omega)
  rw [rz] at hs ⊢
  generalize hG1 : bset g 31 w.width.toUInt64 = G1 at hs ⊢
  have e1 : ∀ i : UInt64, i.toNat ≠ 31 → bget G1 i = bget g i := fun i hi => by rw [← hG1]; exact bget_bset_other _ _ _ _ (by simp; omega)
  have l1 : G1.length = g.length := by rw [← hG1, length_bset]
  have R2 := rep_scratch (h' := G1) R1 (fun i _ a => e1 i a) (by rw [← hG1]; exact drop_bset0 _ _ _ (by decide))
  generalize hQ : bget g (d7 + 8 * st.defs.length.toUInt64 + 1) + w.width.toUInt64 - w.width.toUInt64 * b01 n1 = Q at hs ⊢
  have hw20 : w.width < 2 ^ 20 := by rw [hty] at hty20; exact hty20
  by_cases hq : (1048575 : UInt64) < Q
  · rw [ite_eq_left hq] at hs; exact absurd (bget_bset_zero G1) hs
  rw [ite_eq_right hq] at hs ⊢
  have capN : ¬ 2 ^ 20 ≤ (if n1 = true then st.cur.npw else st.cur.npw + w.width) := by
    intro hle; apply hq
    rw [← hQ, c1, UInt64.lt_iff_toNat_lt, show (1048575 : UInt64).toNat = 1048575 from rfl]
    cases n1
    · simp only [b01, Bool.false_eq_true, ite_false, UInt64.mul_zero, UInt64.sub_zero] at hle ⊢
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show st.cur.npw < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show w.width < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show st.cur.npw + w.width < 2 ^ 64 by omega)]
      omega
    · simp only [ite_true] at hle; omega
  generalize hH0 : bset G1 (d7 + 8 * st.defs.length.toUInt64 + 1) Q = H0 at hs ⊢
  have e0 : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 1 → bget H0 i = bget G1 i := by
    intro i a1; rw [← hH0, bget_bset_other _ _ _ _ (by rw [rk 1 (by decide)]; (try simp) <;> omega)]
  have r12 : bget H0 12 = st.defs.length.toUInt64 := by rw [e0 12 (by (try simp) <;> omega), e1 12 (by decide), hj]
  have r27 : bget H0 27 = bget g 27 := by rw [e0 27 (by (try simp) <;> omega), e1 27 (by decide)]
  have r2 : bget H0 (d7 + 8 * st.defs.length.toUInt64 + 2) = bget g (d7 + 8 * st.defs.length.toUInt64 + 2) := by
    rw [e0 _ (by rw [rk 2 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 2 (by decide)]; (try simp) <;> omega)]
  have r6 : bget H0 (d7 + 8 * st.defs.length.toUInt64 + 6) = bget g (d7 + 8 * st.defs.length.toUInt64 + 6) := by
    rw [e0 _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 6 (by decide)]; (try simp) <;> omega)]
  unfold v200 at hs ⊢
  simp only [r12, r27, r2, r6] at hs ⊢
  by_cases hJ : ¬ bget g 27 < d8
  · simp only [hJ, ite_false] at hs; exact absurd (v1_zero _ _ _ _ (v1_zero _ _ _ _ (by rw [bget_bset_other _ _ _ _ (by decide)]; exact bget_bset_zero _))) hs
  have hJ : bget g 27 < d8 := Decidable.of_not_not hJ
  simp only [hJ, ite_true] at hs ⊢
  have hJn : (bget g 27).toNat < ly%npar := UInt64.lt_iff_toNat_lt.mp hJ
  have ip : (d6 + bget g 27).toNat = ly%par + (bget g 27).toNat := by
    rw [UInt64.toNat_add, show (d6 : UInt64).toNat = ly%par from rfl]; omega
  have g27 : bget G1 27 = bget g 27 := e1 27 (by decide)
  generalize hH : bset (bset (bset (bset H0 (d6 + bget g 27) (bget g 25)) 27 (bget g 27 + 1))
      (d7 + 8 * st.defs.length.toUInt64 + 2) (bget g (d7 + 8 * st.defs.length.toUInt64 + 2) + 1 - b01 n1))
      (d7 + 8 * st.defs.length.toUInt64 + 6) (bget g (d7 + 8 * st.defs.length.toUInt64 + 6) + 1) = H at hs ⊢
  have lH : H.length = G1.length := by rw [← hH, ← hH0]; simp [length_bset]
  have eH : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 2 → i.toNat ≠ 147520 + 8 * st.defs.length + 6 → i.toNat ≠ 27 →
      i.toNat ≠ ly%par + (bget g 27).toNat → bget H i = bget H0 i := by
    intro i a2 a6 a27 ap
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide)]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [ip]; omega)]
  have cH : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 1 →
      i.toNat ≠ 147520 + 8 * st.defs.length + 2 → i.toNat ≠ 147520 + 8 * st.defs.length + 6 → i.toNat ≠ 27 →
      i.toNat ≠ ly%par + (bget g 27).toNat → bget H i = bget G1 i := fun i a1 a2 a6 a27 ap => by
    rw [eH i a2 a6 a27 ap, e0 i a1]
  have es : ShTabAgree G1 H := fun i a _ => cH i (by omega) (by omega) (by omega) (by omega) (by omega)
  have es' : ShTabAgree g G1 := fun i a _ => e1 i (by omega)
  have q6 : bget H (d7 + 8 * st.defs.length.toUInt64 + 6) = bget g (d7 + 8 * st.defs.length.toUInt64 + 6) + 1 := by
    rw [← hH, bget_bset_eq _ _ _ _ rfl (by rw [rk 6 (by decide)]; simp [length_bset, ← hH0, ← hG1]; omega)]
  have q2 : bget H (d7 + 8 * st.defs.length.toUInt64 + 2) = bget g (d7 + 8 * st.defs.length.toUInt64 + 2) + 1 - b01 n1 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide), rk 2 (by decide)]; (try simp) <;> omega),
      bget_bset_eq _ _ _ _ rfl (by rw [rk 2 (by decide)]; simp [length_bset, ← hH0, ← hG1]; omega)]
  have q27 : bget H 27 = bget g 27 + 1 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide)]; (try simp) <;> omega),
      bget_bset_eq _ _ _ _ rfl (by simp [length_bset, ← hH0, ← hG1]; omega)]
  have qP : bget H (d6 + bget g 27) = bget g 25 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide), ip]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide), ip]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [ip]; (try simp) <;> omega), bget_bset_eq _ _ _ _ rfl (by rw [ip]; simp [length_bset, ← hH0, ← hG1]; omega)]
  have q1 : bget H (d7 + 8 * st.defs.length.toUInt64 + 1) = Q := by
    rw [eH _ (by rw [rk 1 (by decide)]; (try simp) <;> omega) (by rw [rk 1 (by decide)]; (try simp) <;> omega) (by rw [rk 1 (by decide)]; (try simp) <;> omega) (by rw [rk 1 (by decide)]; (try simp) <;> omega),
      ← hH0, bget_bset_eq _ _ _ _ rfl (by rw [rk 1 (by decide)]; simp [length_bset, ← hG1]; omega)]
  have q3 : bget H (d7 + 8 * st.defs.length.toUInt64 + 3) = bget g (d7 + 8 * st.defs.length.toUInt64 + 3) := by
    rw [cH _ (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega)
      (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 3 (by decide)]; (try simp) <;> omega)]
  have q4 : bget H (d7 + 8 * st.defs.length.toUInt64 + 4) = bget g (d7 + 8 * st.defs.length.toUInt64 + 4) := by
    rw [cH _ (by rw [rk 4 (by decide)]; (try simp) <;> omega) (by rw [rk 4 (by decide)]; (try simp) <;> omega) (by rw [rk 4 (by decide)]; (try simp) <;> omega)
      (by rw [rk 4 (by decide)]; (try simp) <;> omega) (by rw [rk 4 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 4 (by decide)]; (try simp) <;> omega)]
  have ed : H.drop ly%hsh = G1.drop ly%hsh := by
    rw [← hH, ← hH0, drop_bset0 _ _ _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), drop_bset0 _ _ _ (by rw [rk 2 (by decide)]; (try simp) <;> omega),
      drop_bset0 _ _ _ (by decide), drop_bset0 _ _ _ (by rw [ip]; (try simp) <;> omega), drop_bset0 _ _ _ (by rw [rk 1 (by decide)]; (try simp) <;> omega)]
  have RC := rep_cur (h := G1) (h' := H) R2 hfs
    { st.cur with npw := if n1 then st.cur.npw else st.cur.npw + w.width, params := st.cur.params ++ [w],
                  nni := if n1 then st.cur.nni else st.cur.nni + 1 } 1 rfl
    (fun i hi => by exact ⟨by simp; omega, by simp [List.getElem_append_left hi]⟩) (by simp) (by rw [g27]; omega) ed
    (fun i a b c => by
      rw [g27] at c
      exact cH i (by omega) (by omega) (by omega) a (by omega))
    (by rw [q27, g27]; simp; omega)
    (by
      rw [q1, ← hQ, c1]
      apply UInt64.toNat_inj.mp
      cases n1 <;> simp [b01] <;> omega)
    (by
      rw [q2]; simp only []
      cases n1
      · simp only [b01, Bool.false_eq_true, ite_false, UInt64.sub_zero]
        rw [UInt64.toNat_add, c2]; simp only [show (1 : UInt64).toNat = 1 from rfl]; omega
      · simp only [b01, ite_true, UInt64.add_sub_cancel]; exact c2)
    (by rw [q3]; exact (c3.frame es').frame es) (by rw [q4]; exact c4)
    (by rw [q6]; simp only []; rw [UInt64.toNat_add]; simp only [show (1 : UInt64).toNat = 1 from rfl]; rw [c6]; simp; omega)
    (fun i hi => by
      have i0 : i = 0 := by omega
      subst i0
      simp only [g27, show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero, qP, Nat.add_zero]
      simp
      exact (sw.frame es').frame es)
  have hp7 : (bget g 3).toNat ≤ (bget g 7).toNat := hK.le
  have it : (d11 + bget g 3).toNat = ly%tok + (bget g 3).toNat := by
    rw [UInt64.toNat_add, show d11.toNat = ly%tok from rfl]; omega
  have p3 : bget H 3 = bget g 3 := by
    rw [cH 3 (by (try simp) <;> omega) (by (try simp) <;> omega) (by (try simp) <;> omega) (by decide) (by (try simp) <;> omega),
      e1 3 (by decide)]
  have pt : bget H (d11 + bget g 3) = 17 := by
    rw [cH _ (by rw [it]; omega) (by rw [it]; omega) (by rw [it]; omega) (by rw [it]; omega) (by rw [it]; omega),
      e1 _ (by rw [it]; omega), t17]
  have hKH : TokAt H (bget g 3) st.toks := by rw [← p3]; exact RC.toks
  obtain ⟨rest, et, kr⟩ := tok_kw hKH RC.tokens RC.tsLen pt (by decide) (by decide) (by decide)
  have R3 := rep_cursor RC (bget g 3 + 1) kr
  have hs1 : bget (v1 (bset H 3 (bget g 3 + 1)) 74 0 0) 0 ≠ 0 := fun e => hs (v1_zero _ _ _ _ e)
  have R4 := rep_push .stateTy 0 0 R3 (by simp [inDefF, Frame.isDefs]) trivial hs1
  have R5 := rep_push .tyAtom 0 0 R4 (by simp [inDefF, Frame.isDefs]) trivial hs
  refine ⟨[.tyAtom, .stateTy], _, ?_, R5⟩
  simp only [show (17 : UInt64).toNat = 17 from rfl] at et
  rw [← hn1'] at capN ⊢
  simp at capN
  simp [stateF, et, hty, hw, capN]


/-- the cell before the cursor, on the popped heap -/
theorem hprev_pop {h ts : Buf} {st : St} {fs fs' : List Frame} (r : Rep h ts st fs) (n : Nat) {p : Prop}
    (hprev : bget h (d11 + bget h 3 - 1) = 35 → p) :
    bget (bset h 5 n.toUInt64) (d11 + bget (bset h 5 n.toUInt64) 3 - 1) = 35 → p := by
  have hp : (bget h 3).toNat ≤ (bget h 7).toNat := r.toks.le
  have hn7 := (rep_bounds r).1
  have ip : (d11 + bget h 3 - 1).toNat = ly%(tok - 1) + (bget h 3).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp [show d11.toNat = ly%tok from rfl]; omega)),
      UInt64.toNat_add]; simp [show d11.toNat = ly%tok from rfl]; omega
  intro e; apply hprev
  rw [show bget (bset h 5 n.toUInt64) 3 = bget h 3 from bget_bset_other _ _ _ _ (by decide)] at e
  rw [bget_bset_other _ _ _ _ (by rw [ip]; (try simp) <;> omega)] at e; exact e

/-- **task 74** (the types of a loop's header) -/
theorem h_stateTy {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.stateTy :: fs)) (hfs : inDefF fs = true)
    {w : Sh} (hty : st.ty = some w) (hnni : st.cur.nni < 2 ^ 63)
    (hnpw20 : st.cur.npw < 2 ^ 20) (hty20 : cw st.ty < 2 ^ 20)
    (hprev : bget h (d11 + bget h 3 - 1) = 35 → prevTok st = some (.k 35)) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF .stateTy st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  have ev : step h = v136 (bset h 5 fs.length.toUInt64) (taskAt h fs.length).a (taskAt h fs.length).b := by rw [E]; rfl
  rw [ev] at hs ⊢
  exact state_core R1 hfs hty hnni hnpw20 hty20 (hprev_pop (fs' := fs) r _ hprev) _ _ hs

theorem v9_zero {h : Buf} {w : UInt64} (h0 : bget h 0 = 0) : bget (v9 h w) 0 = 0 := by
  unfold v9; rw [bget_bset_other _ _ _ _ (by decide)]; exact h0

theorem v200_zero {h : Buf} {w n1 : UInt64} {n : Nat} (hn : n < ly%cap) (h12 : bget h 12 = n.toUInt64) (h0 : bget h 0 = 0) : bget (v200 h w n1) 0 = 0 := by
  have rk : ∀ k : UInt64, k.toNat < 8 → (d7 + 8 * n.toUInt64 + k).toNat = 147520 + 8 * n + k.toNat := fun k hk => defCell _ hn k hk
  unfold v200
  simp only [h12]
  split
  · rename_i hJ
    have hJn : (bget h 27).toNat < ly%npar := UInt64.lt_iff_toNat_lt.mp hJ
    have ip : (d6 + bget h 27).toNat = ly%par + (bget h 27).toNat := by
      rw [UInt64.toNat_add, show (d6 : UInt64).toNat = ly%par from rfl]; omega
    rw [bget_bset_other _ _ _ _ (by rw [rk 6 (by decide)]; simp), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide)]; simp),
      bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by rw [ip]; simp)]
    exact h0
  · exact bget_bset_zero _

theorem ite_zero' {c : Prop} [Decidable c] {x y : Buf} (hx : bget x 0 = 0) (hy : bget y 0 = 0) : bget (if c then x else y) 0 = 0 := by split <;> assumption

/-- a failed heap stays failed through `v136` -/
theorem v136_zero {h : Buf} {a b : UInt64} {n : Nat} (hn : n < ly%cap) (h12 : bget h 12 = n.toUInt64) (h0 : bget h 0 = 0) : bget (v136 h a b) 0 = 0 := by
  have rk : ∀ k : UInt64, k.toNat < 8 → (d7 + 8 * n.toUInt64 + k).toNat = 147520 + 8 * n + k.toNat := fun k hk => defCell _ hn k hk
  have z3 : ∀ (x : Buf) (v : UInt64), bget x 0 = 0 → bget (bset x 3 v) 0 = 0 := fun x v hx => by rw [bget_bset_other _ _ _ _ (by decide)]; exact hx
  have z12 : ∀ (x : Buf) (v : UInt64), bget (bset x 31 v) 12 = bget x 12 := fun x v => bget_bset_other _ _ _ _ (by decide)
  unfold v136
  simp only [h12]
  refine ite_zero' (ite_zero' (ite_zero' (ite_zero' ?_ (bget_bset_zero _)) (bget_bset_zero _)) (ite_zero' (bget_bset_zero _) ?_))
    (ite_zero' (bget_bset_zero _) (ite_zero' (bget_bset_zero _) (v1_zero _ _ _ _ h0)))
  · exact v1_zero _ _ _ _ (v1_zero _ _ _ _ (z3 _ _ (by rw [bget_bset_other _ _ _ _ (by rw [rk 4 (by decide)]; simp)]; exact h0)))
  · generalize bget h (d7 + 8 * n.toUInt64 + 1) + _ - _ = Q
    refine v1_zero _ _ _ _ (v1_zero _ _ _ _ (z3 _ _ (v200_zero hn ?_ ?_)))
    · rw [bget_bset_other _ _ _ _ (by rw [rk 1 (by decide)]; simp; omega)]; unfold v9; rw [z12]; exact h12
    · rw [bget_bset_other _ _ _ _ (by rw [rk 1 (by decide)]; simp)]; exact v9_zero h0

/-- **task 73** (after the header colon): `:=` is the plain body; `→` opens a loop header: npw = 1,
no counter yet, the counter's parameter code 4 first; then the type just read is treated as every other type of the header (`v136`) -/
theorem h_afterColon {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.afterColon :: fs)) (hfs : inDefF fs = true)
    {w : Sh} (hty : st.ty = some w) (hnni : st.cur.nni < 2 ^ 63 - 1) (hty20 : cw st.ty < 2 ^ 20)
    (hprev : bget h (d11 + bget h 3 - 1) = 35 → prevTok st = some (.k 35)) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF .afterColon st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  have ev : step h = v135 (bset h 5 fs.length.toUInt64) (taskAt h fs.length).a (taskAt h fs.length).b := by rw [E]; rfl
  have hprev' := hprev_pop (fs' := fs) r fs.length hprev
  rw [ev] at hs ⊢
  generalize (taskAt h fs.length).a = a at hs ⊢
  generalize (taskAt h fs.length).b = b at hs ⊢
  generalize bset h 5 fs.length.toUInt64 = g at R1 hs hprev' ⊢
  obtain ⟨hn, hlen, har⟩ := rep_bounds R1
  have hK : TokAt g (bget g 3) st.toks := R1.toks
  have hT := R1.tokens
  have sw : ShapeCode g (bget g 25) w := R1.ty w hty
  unfold v135 at hs ⊢
  simp only [] at hs ⊢
  by_cases t9 : bget g (d11 + bget g 3) = 9
  · simp only [t9, beq_self_eq_true, ite_true] at hs ⊢
    obtain ⟨rest, et, _⟩ := tok_kw hK hT R1.tsLen t9 (by decide) (by decide) (by decide)
    simp only [show (9 : UInt64).toNat = 9 from rfl] at et
    obtain ⟨st', e1, e2⟩ := plain_core R1 hfs hty 0 0 hs
    refine ⟨_, st', ?_, e2⟩
    rw [← e1]; simp only [stepF, et, hty]
  simp only [show (bget g (d11 + bget g 3) == 9) = false from by simpa using t9, Bool.false_eq_true, ite_false] at hs ⊢
  by_cases t17 : ¬ bget g (d11 + bget g 3) = 17
  · simp only [show (bget g (d11 + bget g 3) == k42) = false from by simpa [k42] using t17, Bool.false_eq_true, ite_false] at hs
    exact absurd (bget_bset_zero g) hs
  have t17 : bget g (d11 + bget g 3) = 17 := Decidable.of_not_not t17
  simp only [show (bget g (d11 + bget g 3) == k42) = true from by simpa [k42] using t17, ite_true] at hs ⊢
  obtain ⟨rest, et, kr⟩ := tok_kw hK hT R1.tsLen t17 (by decide) (by decide) (by decide)
  have rD := R1.defs
  rw [hfs] at rD
  have d12 := rD.nDefs; have dle := rD.defsLe; have d27 := rD.pfreeLe; have dcur := rD.curRow
  simp only [ite_true] at dcur
  obtain ⟨⟨crow, cs⟩, dlt⟩ := dcur
  have c2 := crow.nni; have c3 := crow.res; have c6 := crow.nparams; have c5 := crow.pfit
  have hj : bget g 12 = st.defs.length.toUInt64 := by apply UInt64.toNat_inj.mp; rw [d12]; simp [Nat.toUInt64]; omega
  have rk : ∀ k : UInt64, k.toNat < 8 → (d7 + 8 * st.defs.length.toUInt64 + k).toNat = 147520 + 8 * st.defs.length + k.toNat :=
    fun k hk => defCell _ dlt k hk
  rw [hj] at hs ⊢
  have R2 := R1
  have e1 : ∀ i : UInt64, i.toNat ≠ 3 → bget g i = bget g i := fun _ _ => rfl
  generalize hH0 : bset (bset g (d7 + 8 * st.defs.length.toUInt64 + 1) 1) (d7 + 8 * st.defs.length.toUInt64 + 4) 0 = H0 at hs ⊢
  have e0 : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 1 → i.toNat ≠ 147520 + 8 * st.defs.length + 4 → bget H0 i = bget g i := by
    intro i a1 a4; rw [← hH0, bget_bset_other _ _ _ _ (by rw [rk 4 (by decide)]; (try (try simp) <;> omega) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 1 (by decide)]; (try (try simp) <;> omega) <;> omega)]
  have r12 : bget H0 12 = st.defs.length.toUInt64 := by rw [e0 12 (by (try (try simp) <;> omega) <;> omega) (by (try (try simp) <;> omega) <;> omega), e1 12 (by decide), hj]
  have r27 : bget H0 27 = bget g 27 := by rw [e0 27 (by (try (try simp) <;> omega) <;> omega) (by (try (try simp) <;> omega) <;> omega), e1 27 (by decide)]
  have r2 : bget H0 (d7 + 8 * st.defs.length.toUInt64 + 2) = bget g (d7 + 8 * st.defs.length.toUInt64 + 2) := by
    rw [e0 _ (by rw [rk 2 (by decide)]; (try simp) <;> omega) (by rw [rk 2 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 2 (by decide)]; (try (try simp) <;> omega) <;> omega)]
  have r6 : bget H0 (d7 + 8 * st.defs.length.toUInt64 + 6) = bget g (d7 + 8 * st.defs.length.toUInt64 + 6) := by
    rw [e0 _ (by rw [rk 6 (by decide)]; (try simp) <;> omega) (by rw [rk 6 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 6 (by decide)]; (try (try simp) <;> omega) <;> omega)]
  unfold v200 at hs ⊢
  simp only [r12, r27, r2, r6] at hs ⊢
  by_cases hJ : ¬ bget g 27 < d8
  · simp only [hJ, ite_false] at hs; exact absurd (v136_zero dlt (by rw [bget_bset_other _ _ _ _ (by decide)]; exact r12) (bget_bset_zero _)) hs
  have hJ : bget g 27 < d8 := Decidable.of_not_not hJ
  simp only [hJ, ite_true] at hs ⊢
  have hJn : (bget g 27).toNat < ly%npar := UInt64.lt_iff_toNat_lt.mp hJ
  have g27 : bget g 27 = bget g 27 := e1 27 (by decide)
  have g5 : bget g (d7 + 8 * st.defs.length.toUInt64 + 5) = bget g (d7 + 8 * st.defs.length.toUInt64 + 5) := e1 _ (by rw [rk 5 (by decide)]; (try simp) <;> omega)
  have ip : (d6 + bget g 27).toNat = ly%par + (bget g 27).toNat := by
    rw [UInt64.toNat_add, show (d6 : UInt64).toNat = ly%par from rfl]; omega
  generalize hH : bset (bset (bset (bset H0 (d6 + bget g 27) 4) 27 (bget g 27 + 1))
      (d7 + 8 * st.defs.length.toUInt64 + 2) (bget g (d7 + 8 * st.defs.length.toUInt64 + 2) + 1 - k0))
      (d7 + 8 * st.defs.length.toUInt64 + 6) (bget g (d7 + 8 * st.defs.length.toUInt64 + 6) + 1) = H at hs ⊢
  have lH : H.length = g.length := by rw [← hH, ← hH0]; simp [length_bset]
  have eH : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 2 → i.toNat ≠ 147520 + 8 * st.defs.length + 6 → i.toNat ≠ 27 →
      i.toNat ≠ ly%par + (bget g 27).toNat → bget H i = bget H0 i := by
    intro i a2 a6 a27 ap
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide)]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [ip]; omega)]
  have cH : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 1 → i.toNat ≠ 147520 + 8 * st.defs.length + 4 →
      i.toNat ≠ 147520 + 8 * st.defs.length + 2 → i.toNat ≠ 147520 + 8 * st.defs.length + 6 → i.toNat ≠ 27 →
      i.toNat ≠ ly%par + (bget g 27).toNat → bget H i = bget g i := fun i a1 a4 a2 a6 a27 ap => by
    rw [eH i a2 a6 a27 ap, e0 i a1 a4]
  have es : ShTabAgree g H := fun i a _ => cH i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have es' : ShTabAgree g g := fun i a _ => e1 i (by omega)
  have q6 : bget H (d7 + 8 * st.defs.length.toUInt64 + 6) = bget g (d7 + 8 * st.defs.length.toUInt64 + 6) + 1 := by
    rw [← hH, bget_bset_eq _ _ _ _ rfl (by rw [rk 6 (by decide)]; simp [length_bset, ← hH0]; omega)]
  have q2 : bget H (d7 + 8 * st.defs.length.toUInt64 + 2) = bget g (d7 + 8 * st.defs.length.toUInt64 + 2) + 1 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide), rk 2 (by decide)]; (try simp) <;> omega),
      bget_bset_eq _ _ _ _ rfl (by rw [rk 2 (by decide)]; simp [length_bset, ← hH0]; omega)]; simp [k0]
  have q27 : bget H 27 = bget g 27 + 1 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide)]; (try simp) <;> omega),
      bget_bset_eq _ _ _ _ rfl (by simp [length_bset, ← hH0]; omega)]
  have qP : bget H (d6 + bget g 27) = 4 := by
    rw [← hH, bget_bset_other _ _ _ _ (by rw [rk 6 (by decide), ip]; (try simp) <;> omega), bget_bset_other _ _ _ _ (by rw [rk 2 (by decide), ip]; (try simp) <;> omega),
      bget_bset_other _ _ _ _ (by rw [ip]; (try simp) <;> omega), bget_bset_eq _ _ _ _ rfl (by rw [ip]; simp [length_bset, ← hH0]; omega)]
  have q1 : bget H (d7 + 8 * st.defs.length.toUInt64 + 1) = 1 := by
    rw [eH _ (by rw [rk 1 (by decide)]; (try simp) <;> omega) (by rw [rk 1 (by decide)]; (try simp) <;> omega) (by rw [rk 1 (by decide)]; (try simp) <;> omega) (by rw [rk 1 (by decide)]; (try simp) <;> omega),
      ← hH0, bget_bset_other _ _ _ _ (by rw [rk 4 (by decide), rk 1 (by decide)]; (try simp) <;> omega),
      bget_bset_eq _ _ _ _ rfl (by rw [rk 1 (by decide)]; simp [length_bset]; omega)]
  have q4 : bget H (d7 + 8 * st.defs.length.toUInt64 + 4) = 0 := by
    rw [eH _ (by rw [rk 4 (by decide)]; (try simp) <;> omega) (by rw [rk 4 (by decide)]; (try simp) <;> omega) (by rw [rk 4 (by decide)]; (try simp) <;> omega) (by rw [rk 4 (by decide)]; (try simp) <;> omega),
      ← hH0, bget_bset_eq _ _ _ _ rfl (by rw [rk 4 (by decide)]; simp [length_bset]; omega)]
  have q3 : bget H (d7 + 8 * st.defs.length.toUInt64 + 3) = bget g (d7 + 8 * st.defs.length.toUInt64 + 3) := by
    rw [cH _ (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega)
      (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega) (by rw [rk 3 (by decide)]; (try simp) <;> omega), e1 _ (by rw [rk 3 (by decide)]; (try simp) <;> omega)]
  have ed : H.drop ly%hsh = g.drop ly%hsh := by
    rw [← hH, ← hH0, drop_bset0 _ _ _ (by rw [rk 6 (by decide)]; (try simp) <;> omega), drop_bset0 _ _ _ (by rw [rk 2 (by decide)]; (try simp) <;> omega),
      drop_bset0 _ _ _ (by decide), drop_bset0 _ _ _ (by rw [ip]; (try simp) <;> omega), drop_bset0 _ _ _ (by rw [rk 4 (by decide)]; (try simp) <;> omega),
      drop_bset0 _ _ _ (by rw [rk 1 (by decide)]; (try simp) <;> omega)]
  have RC := rep_cur (h := g) (h' := H) R2 hfs
    { st.cur with npw := 1, kd := 0, params := st.cur.params ++ [.nt], nni := st.cur.nni + 1 } 1 rfl
    (fun i hi => by (try dsimp only at hi); exact ⟨by simp; omega, by simp [List.getElem_append_left hi]⟩) (by simp) (by rw [g27]; omega) ed
    (fun i a b c => by
      (try dsimp only at b c)
      rw [g27] at c
      exact cH i (by omega) (by omega) (by omega) (by omega) a (by omega))
    (by rw [q27, g27]; simp; omega) (by rw [q1]; rfl)
    (by rw [q2]; simp only []; rw [UInt64.toNat_add]; simp only [show (1 : UInt64).toNat = 1 from rfl]; rw [c2]; omega)
    (by rw [q3]; exact (c3.frame es').frame es) (by rw [q4]; rfl)
    (by rw [q6]; simp only []; rw [UInt64.toNat_add]; simp only [show (1 : UInt64).toNat = 1 from rfl]; rw [c6]; simp; omega)
    (fun i hi => by
      have i0 : i = 0 := by omega
      subst i0
      simp only [g27, show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero, qP, Nat.add_zero]
      simp
      exact .nt)
  have it : (d11 + bget g 3).toNat = ly%tok + (bget g 3).toNat := by
    have := hK.le
    rw [UInt64.toNat_add, show d11.toNat = ly%tok from rfl]; omega
  have p3 : bget H 3 = bget g 3 := by
    rw [cH 3 (by (try simp) <;> omega) (by (try simp) <;> omega) (by (try simp) <;> omega) (by (try simp) <;> omega) (by decide) (by (try simp) <;> omega)]
  have pp : bget H (d11 + bget H 3 - 1) = bget g (d11 + bget g 3 - 1) := by
    have ip : (d11 + bget g 3 - 1).toNat = ly%(tok - 1) + (bget g 3).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [it]; simp; omega)), it]; simp <;> omega
    rw [p3, cH _ (by rw [ip]; omega) (by rw [ip]; omega) (by rw [ip]; omega) (by rw [ip]; omega) (by rw [ip]; omega) (by rw [ip]; omega)]
  obtain ⟨k, st', e1', e2'⟩ := state_core RC hfs (w := w) hty (by simp only; omega) (by simp only; omega) hty20 (by rw [pp]; exact hprev') 0 0 hs
  refine ⟨k, st', ?_, e2'⟩
  simp only [show (17 : UInt64).toNat = 17 from rfl] at et
  simp only [et] at e1'
  simp only [stepF, et]; exact e1'

/-- writes to the scratch cells 21 / 31 and to h[11] (nx) and h[32] (sslot) -/
theorem rep_nxss {h h' ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (nx' ss' : Nat)
    (e : ∀ i : UInt64, i.toNat ≠ 11 → i.toNat ≠ 21 → i.toNat ≠ 31 → i.toNat ≠ 32 → bget h' i = bget h i)
    (ed : h'.drop ly%hsh = h.drop ly%hsh) (h11 : bget h' 11 = nx'.toUInt64) (h32 : bget h' 32 = ss'.toUInt64) :
    Rep h' ts { st with nx := nx', sslot := ss' } fs :=
  r.frame (K := fun i => (i.toNat ≠ 11) ∧ (i.toNat ≠ 21) ∧ (i.toNat ≠ 31) ∧ (i.toNat ≠ 32))
    (fun i ⟨a, b, c, d⟩ => e i a b c d) ed (nx := .inr h11) (sslot := .inr h32)

/-- the state-slot counter h[32] -/
theorem rep_sslot {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (n : Nat) :
    Rep (bset h 32 n.toUInt64) ts { st with sslot := n } fs := by
  obtain ⟨hn, hl, har⟩ := rep_bounds r
  have u : (32 : UInt64).toNat = 32 := rfl
  have e : ∀ i : UInt64, i.toNat ≠ 32 → bget (bset h 32 n.toUInt64) i = bget h i := fun i a => bget_bset_other _ _ _ _ (by rw [u]; omega)
  exact r.frame (K := fun i => i.toNat ≠ 32) e (drop_bset0 _ _ _ (by decide))
    (sslot := .inr (by rw [bget_bset_eq _ _ _ _ rfl (by rw [u]; omega)]))

/-- dropping all bindings: h[4] := 0 -/
theorem rep_binds_clear {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs)  :
    Rep (bset h 4 0) ts { st with binds := [] } fs := by
  obtain ⟨hn, hl, har⟩ := rep_bounds r
  have u : (4 : UInt64).toNat = 4 := rfl
  have e : ∀ i : UInt64, i.toNat ≠ 4 → bget (bset h 4 0) i = bget h i := fun i a => bget_bset_other _ _ _ _ (by rw [u]; omega)
  exact r.frame (K := fun i => i.toNat ≠ 4) e (drop_bset0 _ _ _ (by decide))
    (binds := .inr ⟨by rw [bget_bset_eq _ _ _ _ rfl (by rw [u]; omega)]; rfl, by simp, fun i hi => absurd hi (by simp)⟩)

/-- **an arm starts** (`v214`): `|` read, no bindings, state slots from 1; then the counter's pattern if the counter is the first parameter, else a state's -/
theorem start_core {g ts : Buf} {st : St} {fs : List Frame} (R1 : Rep g ts st fs) (hfs : inDefF fs = true) (stp : Bool) (a b : UInt64) (ha : a = b01 stp)
    (hs : bget (v214 g a b) 0 ≠ 0) : ∃ k st', startA stp st = some (k, st') ∧ Rep (v214 g a b) ts st' (k ++ fs) := by
  subst ha
  have hK : TokAt g (bget g 3) st.toks := R1.toks
  unfold v214 at hs ⊢
  by_cases t18 : ¬ bget g (d11 + bget g 3) = 18
  · simp only [show (bget g (d11 + bget g 3) == k43) = false from by simpa [k43] using t18, Bool.false_eq_true, ite_false] at hs
    exact absurd (bget_bset_zero _) hs
  have t18 : bget g (d11 + bget g 3) = 18 := Decidable.of_not_not t18
  simp only [show (bget g (d11 + bget g 3) == k43) = true from by simpa [k43] using t18, ite_true] at hs ⊢
  obtain ⟨r1, et1, kr1⟩ := tok_kw hK R1.tokens R1.tsLen t18 (by decide) (by decide) (by decide)
  have R2 := rep_sslot (rep_binds_clear (rep_cursor R1 (bget g 3 + 1) kr1)) 1
  simp only [show Nat.toUInt64 1 = 1 from rfl] at R2
  generalize bset (bset (bset g 3 (bget g 3 + 1)) 4 0) 32 1 = X at R2 hs ⊢
  have rD := R2.defs
  rw [hfs] at rD
  have dcur := rD.curRow
  simp only [ite_true] at dcur
  obtain ⟨⟨crow, _⟩, dlt⟩ := dcur
  have c4 := crow.loop
  have hj : bget X 12 = st.defs.length.toUInt64 := by apply UInt64.toNat_inj.mp; rw [rD.nDefs]; simp [Nat.toUInt64]; exact (Nat.mod_eq_of_lt (by have := rD.defsLe; simp only at this; omega)).symm
  rw [hj] at hs ⊢
  simp only [show (18 : UInt64).toNat = 18 from rfl] at et1
  by_cases k1 : bget X (d7 + 8 * st.defs.length.toUInt64 + 4) = 1
  · have hkd : st.cur.kd = 1 := by have := c4; rw [k1] at this; exact this.symm
    simp only [k1, beq_self_eq_true, ite_true] at hs ⊢
    exact ⟨[.armCnt stp 1], _, by simp [startA, et1, hkd], rep_push (.armCnt stp 1) (b01 stp) 1 R2 (by simp [inDefF, Frame.isDefs]) ⟨rfl, rfl⟩ hs⟩
  · have hkd : st.cur.kd ≠ 1 := fun e => k1 (by apply UInt64.toNat_inj.mp; exact c4.trans e)
    simp only [show (bget X (d7 + 8 * st.defs.length.toUInt64 + 4) == 1) = false from by simpa using k1, Bool.false_eq_true, ite_false] at hs ⊢
    exact ⟨[.armBind stp 1], _, by simp [startA, et1, hkd], rep_push (.armBind stp 1) (b01 stp) 1 R2 (by simp [inDefF, Frame.isDefs]) ⟨rfl, rfl⟩ hs⟩

/-- **task 75** (the arms start): res := ty, nx := npw (state slots start after the parameters), then `v214` -/
theorem h_armsStart {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.armsStart :: fs)) (hfs : inDefF fs = true)
    {w : Sh} (hty : st.ty = some w) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF .armsStart st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  have ev : step h = v137 (bset h 5 fs.length.toUInt64) (taskAt h fs.length).a (taskAt h fs.length).b := by rw [E]; rfl
  rw [ev] at hs ⊢
  generalize (taskAt h fs.length).a = a at hs ⊢
  generalize (taskAt h fs.length).b = b at hs ⊢
  generalize bset h 5 fs.length.toUInt64 = g at R1 hs ⊢
  obtain ⟨hn, hlen, har⟩ := rep_bounds R1
  have sw : ShapeCode g (bget g 25) w := R1.ty w hty
  have rD := R1.defs
  rw [hfs] at rD
  have d12 := rD.nDefs; have dle := rD.defsLe; have d27 := rD.pfreeLe; have dcur := rD.curRow
  simp only [ite_true] at dcur
  obtain ⟨⟨crow, cs⟩, dlt⟩ := dcur
  have c1 := crow.npw; have c2 := crow.nni; have c3 := crow.res; have c4 := crow.loop; have c6 := crow.nparams; have c5 := crow.pfit; have cp := crow.params
  have hj : bget g 12 = st.defs.length.toUInt64 := by apply UInt64.toNat_inj.mp; rw [d12]; simp [Nat.toUInt64]; omega
  have rk : ∀ k : UInt64, k.toNat < 8 → (d7 + 8 * st.defs.length.toUInt64 + k).toNat = 147520 + 8 * st.defs.length + k.toNat :=
    fun k hk => defCell _ dlt k hk
  unfold v137 at hs ⊢
  by_cases w4 : bget g 25 = 4
  · simp only [w4, beq_self_eq_true, ite_true] at hs; exact absurd (bget_bset_zero g) hs
  simp only [show (bget g 25 == 4) = false from by simpa using w4, Bool.false_eq_true, ite_false] at hs ⊢
  have hw : w ≠ .nt := fun e => by subst e; exact w4 sw.nt_code
  simp only [hj] at hs ⊢
  have f3 : ∀ (b : Buf) (v i : UInt64), i.toNat < 147520 → bget (bset b (d7 + 8 * st.defs.length.toUInt64 + 3) v) i = bget b i :=
    fun b v i hi => bget_bset_other _ _ _ _ (by rw [rk 3 (by decide)]; (try simp) <;> omega)
  have ex : ∀ (b : Buf) (k : UInt64) (v i : UInt64), i.toNat ≠ k.toNat → bget (bset b k v) i = bget b i :=
    fun b k v i hi => bget_bset_other _ _ _ _ (fun e => hi e.symm)
  have q1 : bget (bset g (d7 + 8 * st.defs.length.toUInt64 + 3) (bget g 25)) (d7 + 8 * st.defs.length.toUInt64 + 1) = st.cur.npw.toUInt64 := by
    rw [ex _ _ _ _ (by rw [rk 1 (by decide), rk 3 (by decide)]; (try simp) <;> omega), c1]
  rw [q1] at hs ⊢
  generalize hH1 : bset g (d7 + 8 * st.defs.length.toUInt64 + 3) (bget g 25) = H1 at hs ⊢
  have e1 : ∀ i : UInt64, i.toNat ≠ 147520 + 8 * st.defs.length + 3 → bget H1 i = bget g i := fun i hi => by
    rw [← hH1, ex _ _ _ _ (by rw [rk 3 (by decide)]; (try simp) <;> omega)]
  have q3 : bget H1 (d7 + 8 * st.defs.length.toUInt64 + 3) = bget g 25 := by
    rw [← hH1, bget_bset_eq _ _ _ _ rfl (by rw [rk 3 (by decide)]; (try simp) <;> omega)]
  have RA := rep_cur (h' := H1) R1 hfs { st.cur with res := some w } 0 rfl (fun i hi => ⟨hi, rfl⟩) rfl (by omega)
    (by rw [← hH1]; exact drop_bset0 _ _ _ (by rw [rk 3 (by decide)]; (try simp) <;> omega))
    (fun i a b c => e1 i (by omega)) (by rw [e1 27 (by (try simp) <;> omega)]; rfl)
    (by rw [e1 _ (by rw [rk 1 (by decide)]; (try simp) <;> omega)]; exact c1) (by rw [e1 _ (by rw [rk 2 (by decide)]; (try simp) <;> omega)]; exact c2)
    (by rw [q3]; exact sw.frame (fun i a _ => e1 i (by omega)))
    (by rw [e1 _ (by rw [rk 4 (by decide)]; (try simp) <;> omega)]; exact c4) (by rw [e1 _ (by rw [rk 6 (by decide)]; (try simp) <;> omega)]; exact c6)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  generalize hH2 : bset H1 11 st.cur.npw.toUInt64 = H2 at hs ⊢
  have e2 : ∀ i : UInt64, i.toNat ≠ 11 → bget H2 i = bget H1 i := fun i hi => by rw [← hH2, ex _ _ _ _ (by (try simp) <;> omega)]
  have RB := rep_nxss (h' := H2) RA st.cur.npw st.sslot (fun i a _ _ _ => e2 i a)
    (by rw [← hH2]; exact drop_bset0 _ _ _ (by decide)) (by rw [← hH2]; exact bget_bset_eq _ _ _ _ rfl (by simp [length_bset, ← hH1]; omega))
    (by rw [e2 32 (by decide), e1 32 (by (try simp) <;> omega)]; exact R1.sslot)
  obtain ⟨k, st', e1', e2'⟩ := start_core RB hfs false 0 0 rfl hs
  refine ⟨k, st', ?_, e2'⟩
  rw [← hty] at e1'
  simp only [stepF]
  rw [ite_eq_right (by rw [hty]; simpa using hw)]; exact e1'

end ParInv
