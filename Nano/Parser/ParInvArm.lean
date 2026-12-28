/- Nano/Parser/ParInvArm: Layer-3 handlers for the fuel-loop ARMS (box G, taken over from the parser lead): `h_mkLoop` (task 79, v140:
the step arm's shape code fits the def's result code (`v216`), then the LOOP node, tag 10, two children), `h_zeroDone` (task 77, v139), `h_armBind` (task 76, v138). -/
import Nano.Parser.ParInvPair
import Nano.Parser.ParInvHdr
import Nano.Parser.ParInvNum
namespace ParInv
open C BufL ParSpec ParRun

/-! ## task 79: `mkLoop` (v140) -/
theorem h_mkLoop {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.mkLoop :: fs)) (hD : inDefF fs = true)
    (hnf : fs.all (fun f => !f.isFlat)) (hs : bget (step h) 0 ≠ 0) :
    ∃ fr st', stepF .mkLoop st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r rfl
  simp only [Frame.code] at E
  generalize (taskAt h fs.length).a = a at E
  generalize (taskAt h fs.length).b = b at E
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  have ev : step h = (if v216 (bget g (d5 + 8 * bget g (d3 + bget g 8 - 1) + 3)) (bget g (d7 + 8 * bget g 12 + 3)) = bget g (d7 + 8 * bget g 12 + 3) + 1 then
      v5 g (10 : Nat).toUInt64 (0 : Nat).toUInt64 (0 : Nat).toUInt64 (bget g (d7 + 8 * bget g 12 + 3)) (b01 false) (2 : Nat).toUInt64
      else bset g 0 0) := by rw [E]; simp [v96, v140, b01]
  rw [ev] at hs ⊢
  by_cases c1 : v216 (bget g (d5 + 8 * bget g (d3 + bget g 8 - 1) + 3)) (bget g (d7 + 8 * bget g 12 + 3)) = bget g (d7 + 8 * bget g 12 + 3) + 1
  · rw [ite_eq_left c1] at hs ⊢
    have rA := R1.arena
    have rD : DefsRep g st true := hD ▸ R1.defs
    have h12 : bget g 12 = st.defs.length.toUInt64 := by rw [← rD.nDefs]; simp
    have hres : ShOpt g (bget g (d7 + 8 * bget g 12 + 3)) st.cur.res := by
      rw [h12]; have := rD.curRow; simp only [ite_true] at this; exact this.1.1.res
    obtain ⟨st', em, R2⟩ := rep_v5 R1 hnf 2 10 0 0 st.cur.res false _ hres (by decide) (by decide) (by decide) (by decide) hs
    obtain ⟨hle, _⟩ := mkNode_inv em
    obtain ⟨s, rest, ev2⟩ : ∃ s rest, st.vals = s :: rest := by
      match hv : st.vals with
      | s :: rest => exact ⟨s, rest, rfl⟩
      | [] => simp [hv] at hle
    have l0 : 0 < st.vals.length := by rw [ev2]; simp
    have o0 := opCell rA.nVals rA.valsLe 0 l0
    simp only [show ((0 : Nat) + 1).toUInt64 = 1 from rfl] at o0
    obtain ⟨_, rs⟩ := val_rep rA 0 l0
    have fs' : ShOpt g (bget g (d5 + 8 * opAt g (st.vals.length - 1 - 0) + 3)) (st.vals[0]'l0).sh := rs.fields.2.2.2.1
    rw [← o0] at fs'
    have hsh := v216_fits fs' hres c1
    simp only [ev2, List.getElem_cons_zero] at hsh
    exact ⟨[], st', by simp [stepF, ev2, hsh, em], R2⟩
  · rw [ite_eq_right c1] at hs; exact absurd (stat0 _ (by omega)) hs

/-- the arm flag h[30] -/
theorem rep_arm {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) (a : Bool) :
    Rep (bset h 30 (b01 a)) ts { st with arm := a } fs := by
  obtain ⟨hn, hl, har⟩ := rep_bounds r
  have u : (30 : UInt64).toNat = 30 := rfl
  have e : ∀ i : UInt64, i.toNat ≠ 30 → bget (bset h 30 (b01 a)) i = bget h i := fun i a => bget_bset_other _ _ _ _ (by rw [u]; omega)
  exact r.frame (K := fun i => i.toNat ≠ 30) e (drop_bset0 _ _ _ (by decide))
    (arm := .inr (bget_bset_eq _ _ _ _ rfl (by rw [u]; omega)))

/-! ## what follows a pattern (`v213`): the next state's pattern or the arm's body -/
theorem v213_ok {h ts : Buf} {st : St} {fs : List Frame} {a b : UInt64} {stp : Bool} {b0 : Nat} (R : Rep h ts st fs) (hD : inDefF fs = true)
    (ha : a = b01 stp) (hb : b.toNat = b0) (hs : bget (v213 h a b) 0 ≠ 0) :
    ∃ t r fr, st.toks = t :: r ∧ nextA stp b0 t { st with toks := r } = some (fr, { st with toks := r }) ∧ Rep (v213 h a b) ts { st with toks := r } (fr ++ fs) := by
  obtain ⟨hn, hl, har⟩ := rep_bounds R
  have rD : DefsRep h st true := hD ▸ R.defs
  have h12 : bget h 12 = st.defs.length.toUInt64 := by rw [← rD.nDefs]; simp
  have dcur := rD.curRow; simp only [ite_true] at dcur
  obtain ⟨⟨crow, _⟩, dlt⟩ := dcur
  have c6 := crow.nparams
  have x12 : bget (bset h 3 (bget h 3 + 1)) 12 = st.defs.length.toUInt64 := by rw [bget_bset_other _ _ _ _ (by decide)]; exact h12
  have x6 : bget (bset h 3 (bget h 3 + 1)) (d7 + 8 * st.defs.length.toUInt64 + 6) = bget h (d7 + 8 * st.defs.length.toUInt64 + 6) :=
    bget_bset_other _ _ _ _ (by rw [defCell _ dlt 6 (by decide)]; simp)
  have lt : b < bget h (d7 + 8 * st.defs.length.toUInt64 + 6) ↔ b0 < st.cur.params.length := by rw [UInt64.lt_iff_toNat_lt, hb, c6]
  have fl : ∀ {P : Prop}, bget (bset (bset h 3 (bget h 3 + 1)) 0 0) 0 ≠ 0 → P := fun x => absurd (stat0 _ (by simp [length_bset]; omega)) x
  unfold v213 at hs ⊢
  simp only [x12, x6, beq_iff_eq, k40, k44] at hs ⊢
  by_cases c : b < bget h (d7 + 8 * st.defs.length.toUInt64 + 6)
  · rw [ite_eq_left c] at hs ⊢
    by_cases c15 : bget h (d11 + bget h 3) = 15
    · rw [ite_eq_left c15] at hs ⊢
      obtain ⟨r, et, tr⟩ := tok_kw R.toks R.tokens R.tsLen c15 (by decide) (by decide) (by decide)
      have R2 := rep_cursor R (bget h 3 + 1) tr
      exact ⟨_, r, [.armBind stp b0], et, by unfold nextA; rw [ite_eq_left (show b0 < st.cur.params.length from lt.mp c)]; exact ite_eq_left rfl,
        rep_push (.armBind stp b0) a b R2 rfl ⟨ha, hb⟩ hs⟩
    · rw [ite_eq_right c15] at hs; exact fl hs
  · rw [ite_eq_right c] at hs ⊢
    have nl : ¬ b0 < st.cur.params.length := fun x => c (lt.mpr x)
    by_cases c19 : bget h (d11 + bget h 3) = 19
    · rw [ite_eq_left c19] at hs ⊢
      obtain ⟨r, et, tr⟩ := tok_kw R.toks R.tokens R.tsLen c19 (by decide) (by decide) (by decide)
      have R2 := rep_cursor R (bget h 3 + 1) tr
      refine ⟨_, r, armK stp, et, by unfold nextA; rw [ite_eq_right (show ¬ b0 < st.cur.params.length from nl)]; exact ite_eq_left rfl, ?_⟩
      cases stp with
      | false =>
        have a0 : a = 0 := ha
        rw [ite_eq_left a0] at hs ⊢
        have R3 := rep_push .zeroDone 0 0 R2 rfl trivial (fun z => hs (v1_zero _ _ _ _ z))
        exact rep_push (.expr 0 0) 0 0 R3 rfl ⟨rfl, rfl⟩ hs
      | true =>
        have a0 : a ≠ 0 := by rw [ha]; decide
        rw [ite_eq_right a0] at hs ⊢
        have R3 := rep_push .defEnd 0 0 R2 rfl trivial (fun z => hs (v1_zero _ _ _ _ (v1_zero _ _ _ _ z)))
        have R4 := rep_push .mkLoop 0 0 R3 rfl trivial (fun z => hs (v1_zero _ _ _ _ z))
        exact rep_push (.expr 0 1) 0 1 R4 rfl ⟨rfl, rfl⟩ hs
    · rw [ite_eq_right c19] at hs; exact fl hs

theorem v213_zero (h : Buf) (a b : UInt64) (h0 : bget h 0 = 0) : bget (v213 h a b) 0 = 0 := by
  have e3 : bget (bset h 3 (bget h 3 + 1)) 0 = 0 := by rw [bget_bset_other _ _ _ _ (by decide)]; exact h0
  unfold v213
  exact ite_zero' (ite_zero' (v1_zero _ _ _ _ e3) (bget_bset_zero _))
    (ite_zero' (ite_zero' (v1_zero _ _ _ _ (v1_zero _ _ _ _ e3)) (v1_zero _ _ _ _ (v1_zero _ _ _ _ (v1_zero _ _ _ _ e3)))) (bget_bset_zero _))

/-! ## task 77: `zeroDone` (v139) -/
theorem h_zeroDone {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.zeroDone :: fs)) (hD : inDefF fs = true)
    (hv : st.vals ≠ []) (hs : bget (step h) 0 ≠ 0) :
    ∃ fr st', stepF .zeroDone st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r rfl
  simp only [Frame.code] at E
  generalize (taskAt h fs.length).a = a at E
  generalize (taskAt h fs.length).b = b at E
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  have ev : step h = if v216 (bget g (d5 + 8 * bget g (d3 + bget g 8 - 1) + 3)) (bget g (d7 + 8 * bget g 12 + 3)) = bget g (d7 + 8 * bget g 12 + 3) + 1 then v214 (bset g 30 1) 1 0 else bset g 0 0 := by
    rw [E]; simp [v96, v139]
  rw [ev] at hs ⊢
  by_cases c1 : v216 (bget g (d5 + 8 * bget g (d3 + bget g 8 - 1) + 3)) (bget g (d7 + 8 * bget g 12 + 3)) = bget g (d7 + 8 * bget g 12 + 3) + 1
  · rw [ite_eq_left c1] at hs ⊢
    have rA := R1.arena
    have rD : DefsRep g st true := hD ▸ R1.defs
    have h12 : bget g 12 = st.defs.length.toUInt64 := by rw [← rD.nDefs]; simp
    have hres : ShOpt g (bget g (d7 + 8 * bget g 12 + 3)) st.cur.res := by
      rw [h12]; have := rD.curRow; simp only [ite_true] at this; exact this.1.1.res
    obtain ⟨z, rest, ev2⟩ : ∃ z rest, st.vals = z :: rest := by
      match hv' : st.vals with
      | z :: rest => exact ⟨z, rest, rfl⟩
      | [] => exact absurd hv' hv
    have l0 : 0 < st.vals.length := by rw [ev2]; simp
    have o0 := opCell rA.nVals rA.valsLe 0 l0
    simp only [show ((0 : Nat) + 1).toUInt64 = 1 from rfl] at o0
    obtain ⟨_, rs⟩ := val_rep rA 0 l0
    have fz : ShOpt g (bget g (d5 + 8 * opAt g (st.vals.length - 1 - 0) + 3)) (st.vals[0]'l0).sh := rs.fields.2.2.2.1
    rw [← o0] at fz
    have hsh := v216_fits fz hres c1
    simp only [ev2, List.getElem_cons_zero] at hsh
    obtain ⟨k, st', e1, e2⟩ := start_core (rep_arm R1 true) hD true 1 0 rfl hs
    refine ⟨k, st', ?_, e2⟩
    simp only [stepF, ev2, hsh, ite_true]; rw [← ev2]; exact e1
  · rw [ite_eq_right c1] at hs; exact absurd (stat0 _ (by omega)) hs

/-! ## task 78: `armCnt` (v212), the counter's pattern -/
/-- the zero arm: `0` -/
theorem h_armCnt0 {h ts : Buf} {st : St} {b0 : Nat} {fs : List Frame} (r : Rep h ts st (.armCnt false b0 :: fs)) (hD : inDefF fs = true)
    (hs : bget (step h) 0 ≠ 0) : ∃ fr st', stepF (.armCnt false b0) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, ea, R1⟩ := rep_pop r rfl
  simp only [Frame.code, FrameArgs] at E ea
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E ea
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  obtain ⟨hn, hl, har⟩ := rep_bounds R1
  have a0 : a = 0 := ea.1
  have ev : step h = if bget g (d11 + bget g 3) = 5 then (if bget (v87 g (bget g 3)) 31 = 0 then v213 (bset (v87 g (bget g 3)) 3 (bget g 3 + 9)) a b
      else bset (v87 g (bget g 3)) 0 0) else bset g 0 0 := by rw [E]; simp [v96, v212, a0]
  rw [ev] at hs ⊢
  by_cases c : bget g (d11 + bget g 3) = 5
  · rw [ite_eq_left c] at hs ⊢
    obtain ⟨v, t4, et⟩ := tok_num R1.toks R1.tokens c
    have r3 := R1.toks; rw [et] at r3
    obtain ⟨e87, hv, tr, _⟩ := v87_tok r3
    rw [e87] at hs ⊢
    have c31 : ∀ j : UInt64, j.toNat ≠ 31 → bget (bset g 31 v.toUInt64) j = bget g j := fun j a => bget_bset_other _ _ _ _ (by simp; omega)
    rw [bb31 g (by omega)] at hs ⊢
    by_cases c1 : v.toUInt64 = 0
    · rw [ite_eq_left c1] at hs ⊢
      have hv1 : v = 0 := u_one hv (c := 0) (by decide) c1
      subst hv1
      have R2 : Rep (bset g 31 (0 : Nat).toUInt64) ts st fs := rep_scratch R1 (fun j _ a => c31 j a) (drop_bset0 _ _ _ (by decide))
      have tr' : TokAt (bset g 31 (0 : Nat).toUInt64) (bget g 3 + 9) t4 :=
        tokAt_frame ⟨c31 7 (by decide), fun j hj => c31 j (by omega)⟩ hn tr
      obtain ⟨t, rr, fr, et4, e1, R4⟩ := v213_ok (stp := false) (rep_cursor R2 (bget g 3 + 9) tr') hD ea.1 ea.2 hs
      simp only at et4
      refine ⟨fr, _, ?_, R4⟩
      simp only [stepF, et, et4]; exact e1
    · rw [ite_eq_right c1] at hs; exact absurd (stat0 _ (by simp only [length_bset]; omega)) hs
  · rw [ite_eq_right c] at hs; exact absurd (stat0 _ (by omega)) hs

/-- `+ 1` after the counter's name in the step arm -/
def cntSucc (h : Buf) (a b : UInt64) : Buf :=
  if bget h (d11 + bget h 3) = 10 then
    (if bget h (d11 + bget h 3 + 1) = 5 then
      (if bget (v87 h (bget h 3 + 1)) 31 = 1 then v213 (bset (v87 h (bget h 3 + 1)) 3 (bget h 3 + 10)) a b else bset (v87 h (bget h 3 + 1)) 0 0)
     else bset h 0 0)
  else bset h 0 0

theorem cntSucc_zero (h : Buf) (a b : UInt64) (h0 : bget h 0 = 0) : bget (cntSucc h a b) 0 = 0 := by
  have v0 : ∀ p, bget (v87 h p) 0 = 0 := fun p => by unfold v87; rw [bget_bset_other _ _ _ _ (by decide)]; exact h0
  unfold cntSucc
  exact ite_zero' (ite_zero' (ite_zero' (v213_zero _ _ _ (by rw [bget_bset_other _ _ _ _ (by decide)]; exact v0 _)) (bget_bset_zero _)) (bget_bset_zero _)) (bget_bset_zero _)

theorem cntSucc_ok {h ts : Buf} {st : St} {fs : List Frame} {a b : UInt64} {b0 : Nat} (R : Rep h ts st fs) (hD : inDefF fs = true)
    (ha : a = b01 true) (hb : b.toNat = b0) (hs : bget (cntSucc h a b) 0 ≠ 0) :
    ∃ t r fr, st.toks = .k 10 :: .num 1 :: t :: r ∧ nextA true b0 t { st with toks := r } = some (fr, { st with toks := r }) ∧
      Rep (cntSucc h a b) ts { st with toks := r } (fr ++ fs) := by
  obtain ⟨hn, hl, har⟩ := rep_bounds R
  unfold cntSucc at hs ⊢
  by_cases c10 : bget h (d11 + bget h 3) = 10
  · rw [ite_eq_left c10] at hs ⊢
    obtain ⟨t3, et, tr3⟩ := tok_kw R.toks R.tokens R.tsLen c10 (by decide) (by decide) (by decide)
    have ass : d11 + bget h 3 + 1 = d11 + (bget h 3 + 1) := by ac_rfl
    rw [ass] at hs ⊢
    by_cases c : bget h (d11 + (bget h 3 + 1)) = 5
    · rw [ite_eq_left c] at hs ⊢
      obtain ⟨v, t4, et3⟩ := tok_num tr3 R.tokens c
      have r3 := tr3; rw [et3] at r3
      obtain ⟨e87, hv, tr, _⟩ := v87_tok r3
      rw [e87] at hs ⊢
      have c31 : ∀ j : UInt64, j.toNat ≠ 31 → bget (bset h 31 v.toUInt64) j = bget h j := fun j a => bget_bset_other _ _ _ _ (by simp; omega)
      rw [bb31 h (by omega)] at hs ⊢
      by_cases c1 : v.toUInt64 = 1
      · rw [ite_eq_left c1] at hs ⊢
        have hv1 : v = 1 := u_one hv (c := 1) (by decide) c1
        subst hv1
        have R2 : Rep (bset h 31 (1 : Nat).toUInt64) ts st fs := rep_scratch R (fun j _ a => c31 j a) (drop_bset0 _ _ _ (by decide))
        have e10 : bget h 3 + 1 + 9 = bget h 3 + 10 := by rw [UInt64.add_assoc]; rfl
        have tr' : TokAt (bset h 31 (1 : Nat).toUInt64) (bget h 3 + 10) t4 :=
          tokAt_frame ⟨c31 7 (by decide), fun j hj => c31 j (by omega)⟩ hn (by rw [← e10]; exact tr)
        obtain ⟨t, rr, fr, et4, e1, R4⟩ := v213_ok (stp := true) (rep_cursor R2 (bget h 3 + 10) tr') hD ha hb hs
        simp only at et4
        exact ⟨t, rr, fr, by rw [et, et3, et4]; rfl, e1, R4⟩
      · rw [ite_eq_right c1] at hs; exact absurd (stat0 _ (by simp only [length_bset]; omega)) hs
    · rw [ite_eq_right c] at hs; exact absurd (stat0 _ (by omega)) hs
  · rw [ite_eq_right c10] at hs; exact absurd (stat0 _ (by omega)) hs

/-- a name that is not bound yet: the cursor past it, the lookup (`v86`, `v7`) -/
theorem name_free {g ts : Buf} {st : St} {fs : List Frame} (R1 : Rep g ts st fs) (c14 : bget g (d11 + bget g 3) = 14) :
    ∃ nm rest g3, st.toks = .id nm :: rest ∧ v7 16777216 (v86 16777216 g (bget g 3 + 1)) (bget (v86 16777216 g (bget g 3 + 1)) 4) (bget g 3) = g3 ∧
      Rep g3 ts { st with toks := rest } fs ∧ NameAt g3 (bget g 3) nm ∧ ShTabAgree g g3 ∧ (bget g3 21 = 0 → findB st.binds nm = none) := by
  obtain ⟨hn, hl, har⟩ := rep_bounds R1
  have rT := R1.tokens
  have h7 : (bget g 7).toNat < 2 ^ 24 := by rw [rT.count]; simp; have := R1.tsLen; omega
  have p3 := R1.toks.le
  obtain ⟨nm, rest, et, hNm, tr⟩ := tok_id R1.toks rT c14
  have hskip := v86_skip nm 16777216 g (bget g 3 + 1) hNm.2.1
    (by rw [U64.toNat_add _ _ (by simp; omega)]; have := hNm.2.2; simp; omega) (by have := hNm.2.2; omega)
  rw [hskip]
  have epos : bget g 3 + 1 + 2 * nm.length.toUInt64 + 1 = bget g 3 + 2 + 2 * nm.length.toUInt64 := by
    rw [show (2 : UInt64) = 1 + 1 from rfl]; ac_rfl
  have R2 := rep_cursor R1 (bget g 3 + 1 + 2 * nm.length.toUInt64 + 1) (by rw [epos]; exact tr)
  have et2 : TokAgree g (bset g 3 (bget g 3 + 1 + 2 * nm.length.toUInt64 + 1)) :=
    ⟨bget_bset_other _ _ _ _ (by decide), fun i hi => bget_bset_other _ _ _ _ (by simp; omega)⟩
  have es2 : ShTabAgree g (bset g 3 (bget g 3 + 1 + 2 * nm.length.toUInt64 + 1)) := fun i a _ => bget_bset_other _ _ _ _ (by simp; omega)
  have hNm2 := nameOK_frame et2 (by omega) hNm
  generalize bset g 3 (bget g 3 + 1 + 2 * nm.length.toUInt64 + 1) = g2 at R2 hNm2 es2 ⊢
  obtain ⟨hn2, hl2, _⟩ := rep_bounds R2
  have h72 : (bget g2 7).toNat < 2 ^ 24 := by rw [R2.tokens.count]; simp; have := R2.tsLen; omega
  obtain ⟨hS, hf⟩ := v7_findB R2.binds h72 (by omega) hNm2
  have hdrop := v7_drop 16777216 g2 (bget g2 4) (bget g 3)
  have R3 := rep_same R2 hS (Or.inl rfl) hdrop
  have et3 : TokAgree g2 (v7 16777216 g2 (bget g2 4) (bget g 3)) := ⟨hS.2 7 (by decide) (by decide), fun i hi => hS.2 i (by omega) (by omega)⟩
  have es3 : ShTabAgree g2 (v7 16777216 g2 (bget g2 4) (bget g 3)) := fun i a _ => hS.2 i (by omega) (by omega)
  refine ⟨nm.map UInt64.toNat, rest, _, et, rfl, R3, ⟨nm, nameOK_frame et3 (by omega) hNm2, rfl⟩, fun i a b => (es3 i a b).trans (es2 i a b), fun h0 => ?_⟩
  rcases hf with ⟨_, hnone⟩ | ⟨i, h21, hi, _⟩
  · exact hnone
  · exfalso
    rw [h21] at h0
    have t1 := congrArg UInt64.toNat h0
    have hle : st.binds.length ≤ 1024 := R3.binds.2.1
    have hi' : i < st.binds.length := hi
    simp at t1; omega

/-- the step arm: `n + 1` -/
theorem h_armCnt1 {h ts : Buf} {st : St} {b0 : Nat} {fs : List Frame} (r : Rep h ts st (.armCnt true b0 :: fs)) (hD : inDefF fs = true)
    (hs : bget (step h) 0 ≠ 0) : ∃ fr st', stepF (.armCnt true b0) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, ea, R1⟩ := rep_pop r rfl
  simp only [Frame.code, FrameArgs] at E ea
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E ea
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  obtain ⟨hn, hl, har⟩ := rep_bounds R1
  have a0 : a = 1 := ea.1
  have ev : step h = if bget g (d11 + bget g 3) = 14 then
      (if bget (v7 16777216 (v86 16777216 g (bget g 3 + 1)) (bget (v86 16777216 g (bget g 3 + 1)) 4) (bget g 3)) 21 = 0 then
        cntSucc (v6 (v7 16777216 (v86 16777216 g (bget g 3 + 1)) (bget (v86 16777216 g (bget g 3 + 1)) 4) (bget g 3)) (bget g 3) 0 0) a b
       else bset (v7 16777216 (v86 16777216 g (bget g 3 + 1)) (bget (v86 16777216 g (bget g 3 + 1)) 4) (bget g 3)) 0 0)
      else bset g 0 0 := by
    rw [E]; simp only [v96, v212, a0, cntSucc]; simp
  rw [ev] at hs ⊢
  by_cases c14 : bget g (d11 + bget g 3) = 14
  · rw [ite_eq_left c14] at hs ⊢
    obtain ⟨nm, rest, g3, et, e3, R3, hx, _, hf⟩ := name_free R1 c14
    rw [e3] at hs ⊢
    by_cases h21 : bget g3 21 = 0
    · rw [ite_eq_left h21] at hs ⊢
      have hs6 : bget (v6 g3 (bget g 3) 0 0) 0 ≠ 0 := fun z => hs (cntSucc_zero _ _ _ z)
      have R4 := rep_v6 R3 (bget g 3) 0 0 nm 0 none hx rfl rfl hs6
      obtain ⟨t, rr, fr, et4, e1, R5⟩ := cntSucc_ok R4 hD ea.1 ea.2 hs
      simp only at et4
      refine ⟨fr, _, ?_, R5⟩
      simp only [stepF, et, et4, hf h21]; exact e1
    · rw [ite_eq_right h21] at hs; exact absurd (stat0 _ (by have := (rep_bounds R3).2.1; omega)) hs
  · rw [ite_eq_right c14] at hs; exact absurd (stat0 _ (by omega)) hs

/-! ### task 76 `armBind` (`v138`) -/

/-- tail of `v138` (`f` = the current def row): before the counter's place `,` and the counter's pattern, else as `v213` -/
def ab2 (h : Buf) (a b f : UInt64) : Buf :=
  if b + 1 = bget h (f + 4) then
    (if bget (bset h 3 (bget h 3 + 1)) (d11 + bget h 3) = 15 then v1 (bset h 3 (bget h 3 + 1)) 78 a (b + 1) else bset (bset h 3 (bget h 3 + 1)) 0 0)
  else v213 h a (b + 1)

def ab1 (h : Buf) (p s w n1 a b f : UInt64) : Buf :=
  if bget h 21 = 0 then
    ab2 (bset (v9 (bset (v6 h p s w) (d9 + 4 * (bget (v6 h p s w) 4 - 1) + 3) n1) w) 32
      (s + bget (v9 (bset (v6 h p s w) (d9 + 4 * (bget (v6 h p s w) 4 - 1) + 3) n1) w) 31
         - bget (v9 (bset (v6 h p s w) (d9 + 4 * (bget (v6 h p s w) 4 - 1) + 3) n1) w) 31 * n1)) a b f
  else bset h 0 0

theorem v138_eq (g a b) : v138 g a b =
    if bget g (d11 + bget g 3) = 14 then
      ab1 (v7 16777216 (v86 16777216 g (bget g 3 + 1)) (bget (v86 16777216 g (bget g 3 + 1)) 4) (bget g 3)) (bget g 3) (bget g 32)
        (bget g (d6 + bget g (d7 + 8 * bget g 12 + 5) + b))
        (if (if bget g (d6 + bget g (d7 + 8 * bget g 12 + 5) + b) = 3 then v203 16777216 g (bget g (d7 + 8 * bget g 12 + 5)) b else 1) = 0 then 1 else 0)
        a b (d7 + 8 * bget g 12)
    else bset g 0 0 := by
  unfold v138 ab1 ab2
  simp only [beq_iff_eq, k40, k0, k1]

/-- the machine's step after the binder of the state `b0` -/
def armNext (stp : Bool) (b0 : Nat) (t : Tok) (st : St) : Option (List Frame × St) :=
  if b0 + 1 = st.cur.kd then (if t = .k 15 then some ([.armCnt stp (b0 + 1)], st) else none) else nextA stp (b0 + 1) t st

theorem ab2_ok {h ts : Buf} {st : St} {fs : List Frame} {a b f : UInt64} {stp : Bool} {b0 : Nat} (R : Rep h ts st fs) (hD : inDefF fs = true)
    (ha : a = b01 stp) (hb : b.toNat = b0) (hf : f = d7 + 8 * st.defs.length.toUInt64) (hb4 : b0 < ly%npar) (hs : bget (ab2 h a b f) 0 ≠ 0) :
    ∃ t r fr, st.toks = t :: r ∧ armNext stp b0 t { st with toks := r } = some (fr, { st with toks := r }) ∧
      Rep (ab2 h a b f) ts { st with toks := r } (fr ++ fs) := by
  obtain ⟨hn, hl, har⟩ := rep_bounds R
  have rD : DefsRep h st true := hD ▸ R.defs
  have dcur := rD.curRow; simp only [ite_true] at dcur
  obtain ⟨⟨crow, _⟩, dlt⟩ := dcur
  have c4 := crow.loop
  have b1 : (b + 1).toNat = b0 + 1 := by rw [UInt64.toNat_add]; simp; omega
  have eq : b + 1 = bget h (f + 4) ↔ b0 + 1 = st.cur.kd := by rw [hf, ← UInt64.toNat_inj, b1, c4]
  have ex : bget (bset h 3 (bget h 3 + 1)) (d11 + bget h 3) = bget h (d11 + bget h 3) := by
    have := R.toks.le
    exact bget_bset_other _ _ _ _ (by rw [UInt64.toNat_add, show d11.toNat = ly%tok from rfl]; simp; omega)
  unfold ab2 at hs ⊢
  unfold armNext
  by_cases c : b + 1 = bget h (f + 4)
  · rw [ite_eq_left c, ex] at hs ⊢
    by_cases c15 : bget h (d11 + bget h 3) = 15
    · rw [ite_eq_left c15] at hs ⊢
      obtain ⟨r, et, tr⟩ := tok_kw R.toks R.tokens R.tsLen c15 (by decide) (by decide) (by decide)
      have R2 := rep_cursor R (bget h 3 + 1) tr
      exact ⟨_, r, [.armCnt stp (b0 + 1)], et, by rw [ite_eq_left (show b0 + 1 = st.cur.kd from eq.mp c)]; exact ite_eq_left rfl, rep_push (.armCnt stp (b0 + 1)) a (b + 1) R2 rfl ⟨ha, b1⟩ hs⟩
    · rw [ite_eq_right c15] at hs; exact absurd (stat0 _ (by simp [length_bset]; omega)) hs
  · rw [ite_eq_right c] at hs ⊢
    obtain ⟨t, r, fr, e1, e2, e3⟩ := v213_ok (stp := stp) R hD ha b1 hs
    exact ⟨t, r, fr, e1, by rw [ite_eq_right (show ¬ b0 + 1 = st.cur.kd from fun x => c (eq.mpr x))]; exact e2, e3⟩

/-- the input flag of the newest binding row may be rewritten -/
theorem rep_flag {g ts : Buf} {st : St} {fs : List Frame} (R : Rep g ts st fs) (bs : List Bd) (bd : Bd) (hb : st.binds = bs ++ [bd])
    (f : Bool) :
    Rep (bset g (d9 + 4 * (bget g 4 - 1) + 3) (b01 f)) ts { st with binds := bs ++ [{ bd with inp := f }] } fs := by
  obtain ⟨hn7, hl, har⟩ := rep_bounds R
  have rB := R.binds
  obtain ⟨b4, bl, brows⟩ := rB
  rw [hb] at b4 bl brows
  simp only [List.length_append, List.length_singleton] at b4 bl
  have e41 : bget g 4 - 1 = bs.length.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [b4]; simp))]; simp; omega
  rw [e41]
  have ci := rowCell bs.length (by omega) 3 (by decide)
  simp only [show (3 : UInt64).toNat = 3 from rfl] at ci
  generalize hG : bset g (d9 + 4 * bs.length.toUInt64 + 3) (b01 f) = G
  have e : ∀ i : UInt64, i.toNat ≠ ly%bnd + 4 * bs.length + 3 → bget G i = bget g i :=
    fun i a => by rw [← hG]; exact bget_bset_other _ _ _ _ (by rw [ci]; omega)
  have et : TokAgree g G := ⟨e 7 (by simp; omega), fun i hi => e i (by omega)⟩
  have es : ShTabAgree g G := fun i a _ => e i (by omega)
  have cc : ∀ n : UInt64, n.toNat < 64 → bget G n = bget g n := fun n a => e n (by omega)
  refine R.frame (K := fun i => i.toNat ≠ ly%bnd + 4 * bs.length + 3) e (by rw [← hG]; exact drop_bset0 _ _ _ (by rw [ci]; omega))
    (binds := .inr ⟨by rw [cc 4 (by decide)]; simp; omega, by simp; omega, fun i hi => ?_⟩)
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hin : i < bs.length
  · have c : ∀ k : UInt64, k.toNat < 4 → bget G (d9 + 4 * i.toUInt64 + k) = bget g (d9 + 4 * i.toUInt64 + k) :=
      fun k hk => e _ (by rw [rowCell i (by omega) k hk]; omega)
    have c0' := c 0 (by decide); simp only [UInt64.add_zero] at c0'
    obtain ⟨a0, a1, a2, a3⟩ := brows i (by simp; omega)
    simp only [List.getElem_append_left hin] at a0 a1 a2 a3 ⊢
    exact ⟨by rw [c0']; exact nameAt_frame et (by omega) a0, by rw [c 1 (by decide)]; exact a1,
      by rw [c 2 (by decide)]; exact a2.frame es, by rw [c 3 (by decide)]; exact a3⟩
  · have : i = bs.length := by omega
    subst this
    have c : ∀ k : UInt64, k.toNat < 3 → bget G (d9 + 4 * bs.length.toUInt64 + k) = bget g (d9 + 4 * bs.length.toUInt64 + k) :=
      fun k hk => e _ (by rw [rowCell bs.length (by omega) k (by omega)]; omega)
    have c0' := c 0 (by decide); simp only [UInt64.add_zero] at c0'
    obtain ⟨a0, a1, a2, a3⟩ := brows bs.length (by simp)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at a0 a1 a2 a3 ⊢
    exact ⟨by rw [c0']; exact nameAt_frame et (by omega) a0, by rw [c 1 (by decide)]; exact a1,
      by rw [c 2 (by decide)]; exact a2.frame es, by rw [← hG]; exact bget_bset_eq _ _ _ _ rfl (by rw [ci]; omega)⟩

theorem ab2_zero (h : Buf) (a b f : UInt64) (h0 : bget h 0 = 0) : bget (ab2 h a b f) 0 = 0 := by
  have e3 : bget (bset h 3 (bget h 3 + 1)) 0 = 0 := by rw [bget_bset_other _ _ _ _ (by decide)]; exact h0
  unfold ab2
  exact ite_zero' (ite_zero' (v1_zero _ _ _ _ e3) (bget_bset_zero _)) (v213_zero _ _ _ h0)

/-- `v6` followed by the flag write leaves the status and the shape table alone -/
theorem v6flag_sh {h ts : Buf} {st : St} {fs : List Frame} (R : Rep h ts st fs) (p s w n : UInt64) (q : bget h 4 < d14) :
    bget (v6 h p s w) 0 = bget h 0 ∧ ShTabAgree h (bset (v6 h p s w) (d9 + 4 * (bget (v6 h p s w) 4 - 1) + 3) n) := by
  obtain ⟨hn7, hl, har⟩ := rep_bounds R
  have b4 := R.binds.1
  have hlt : st.binds.length < 1024 := by rw [← b4]; exact UInt64.lt_iff_toNat_lt.mp q
  have hn : bget h 4 = st.binds.length.toUInt64 := by rw [← b4]; simp
  obtain ⟨L, e4, c0, c1, c2, c3, U, D⟩ := v6_eff h p s w st.binds.length hn hlt hl
  have e41 : bget (v6 h p s w) 4 - 1 = st.binds.length.toUInt64 := by
    rw [e4]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have ci := rowCell st.binds.length hlt 3 (by decide)
  simp only [show (3 : UInt64).toNat = 3 from rfl] at ci
  rw [e41]
  exact ⟨U 0 (by decide) (Or.inl (by simp; omega)),
    fun i a b => by rw [bget_bset_other _ _ _ _ (by rw [ci]; omega)]; exact U i (by omega) (Or.inl (by omega))⟩

theorem ab1_ok {h ts : Buf} {st : St} {fs : List Frame} {p s wc n1c a b f : UInt64} {stp : Bool} {b0 : Nat} {name : List Nat}
    {w : Sh} {n1 : Bool} (R : Rep h ts st fs) (hD : inDefF fs = true) (hx : NameAt h p name) (hsl : s = st.sslot.toUInt64) (hw : ShapeCode h wc w)
    (hn1 : n1c = b01 n1) (ha : a = b01 stp) (hb : b.toNat = b0) (hf : f = d7 + 8 * st.defs.length.toUInt64) (hb4 : b0 < ly%npar) (h21 : bget h 21 = 0)
    (hs : bget (ab1 h p s wc n1c a b f) 0 ≠ 0) :
    ∃ t r fr, st.toks = t :: r ∧
      armNext stp b0 t { st with toks := r, binds := st.binds ++ [⟨name, st.sslot, some w, n1⟩], sslot := if n1 then st.sslot else st.sslot + w.width } =
        some (fr, { st with toks := r, binds := st.binds ++ [⟨name, st.sslot, some w, n1⟩], sslot := if n1 then st.sslot else st.sslot + w.width }) ∧
      Rep (ab1 h p s wc n1c a b f) ts
        { st with toks := r, binds := st.binds ++ [⟨name, st.sslot, some w, n1⟩],
                  sslot := if n1 then st.sslot else st.sslot + w.width } (fr ++ fs) := by
  obtain ⟨hn7, hl, har⟩ := rep_bounds R
  subst hn1
  unfold ab1 at hs ⊢
  rw [ite_eq_left h21] at hs ⊢
  unfold v9 at hs ⊢
  simp only [] at hs ⊢
  by_cases q : bget h 4 < d14
  · obtain ⟨z0, es5⟩ := v6flag_sh R p s wc (b01 n1) q
    have hs6 : bget (v6 h p s wc) 0 ≠ 0 := by rw [z0, R.status]; split <;> decide
    have R4 := rep_v6 R p s wc name st.sslot (some w) hx hsl hw hs6
    have R5 := rep_flag R4 st.binds ⟨name, st.sslot, some w, false⟩ rfl n1
    have hw5 : ShOpt _ wc (some w) := ShapeCode.frame hw es5
    generalize bset (v6 h p s wc) (d9 + 4 * (bget (v6 h p s wc) 4 - 1) + 3) (b01 n1) = G5 at hs R5 hw5 ⊢
    obtain ⟨_, hl5, _⟩ := rep_bounds R5
    rw [v9_cw hw5] at hs ⊢
    have q31 : bget (bset G5 31 (cw (some w)).toUInt64) 31 = (cw (some w)).toUInt64 := bget_bset_eq _ _ _ _ rfl (by simp; omega)
    rw [q31] at hs ⊢
    have h32 : s + (cw (some w)).toUInt64 - (cw (some w)).toUInt64 * b01 n1 = (if n1 then st.sslot else st.sslot + w.width).toUInt64 := by
      rw [hsl]; cases n1 <;> simp [b01, cw]
    have R7 := rep_nxss (h' := bset (bset G5 31 (cw (some w)).toUInt64) 32 (s + (cw (some w)).toUInt64 - (cw (some w)).toUInt64 * b01 n1))
      R5 st.nx (if n1 then st.sslot else st.sslot + w.width)
      (fun i _ _ i31 i32 => by rw [bget_bset_other _ _ _ _ (fun x => i32 x.symm), bget_bset_other _ _ _ _ (fun x => i31 x.symm)])
      (by rw [drop_bset0 _ _ _ (by decide), drop_bset0 _ _ _ (by decide)])
      (by rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide)]; exact R5.nx)
      (by rw [bget_bset_eq _ _ _ _ rfl (by simp [length_bset]; omega)]; exact h32)
    obtain ⟨t, r, fr, et, hfr, R8⟩ := ab2_ok R7 hD ha hb hf hb4 hs
    exact ⟨t, r, fr, et, hfr, R8⟩
  · exfalso; apply hs
    obtain ⟨b41, b42, _⟩ := R.binds
    have e4 : bget h 4 = 1024 := by
      apply UInt64.toNat_inj.mp
      have q' : ¬ (bget h 4).toNat < 1024 := fun x => q (UInt64.lt_iff_toNat_lt.mpr x)
      show (bget h 4).toNat = 1024
      omega
    have v6e : v6 h p s wc = bset h 0 0 := by unfold v6; rw [ite_eq_right q]
    rw [v6e, show bget (bset h 0 0) 4 = 1024 from by rw [bget_bset_other _ _ _ _ (by decide)]; exact e4]
    apply ab2_zero
    rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide)]
    exact stat0 _ (by omega)

/-- **task 76** (`v138`, one pattern variable of a loop arm) -/
theorem h_armBind {h ts : Buf} {st : St} {stp : Bool} {b0 : Nat} {fs : List Frame} (r : Rep h ts st (.armBind stp b0 :: fs))
    (hD : inDefF fs = true) (hb : b0 < st.cur.params.length) (hs : bget (step h) 0 ≠ 0) :
    ∃ fr st', stepF (.armBind stp b0) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  obtain ⟨E, ea, R1⟩ := rep_pop r rfl
  simp only [Frame.code, FrameArgs] at E ea
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E ea
  generalize bset h 5 fs.length.toUInt64 = g at E R1
  obtain ⟨hn, hl, har⟩ := rep_bounds R1
  have rT := R1.tokens
  have h7 : (bget g 7).toNat < 2 ^ 24 := by rw [rT.count]; simp; have := R1.tsLen; omega
  have p3 := R1.toks.le
  have ev : step h = v138 g a b := by rw [E]; simp [v96]
  rw [ev, v138_eq] at hs ⊢
  by_cases c14 : bget g (d11 + bget g 3) = 14
  · rw [ite_eq_left c14] at hs ⊢
    -- the current def row
    have rD : DefsRep g st true := hD ▸ R1.defs
    have h12 : bget g 12 = st.defs.length.toUInt64 := by rw [← rD.nDefs]; simp
    have row := rD.curRow; simp only [ite_true] at row
    obtain ⟨⟨crow, _⟩, _⟩ := row
    have r6 := crow.nparams; have r5 := crow.pfit; have rc := crow.params
    rw [← h12] at r6 r5 rc
    have eb : b = b0.toUInt64 := by rw [← ea.2]; simp
    have hw := rc b0 hb
    rw [← eb] at hw
    have hv := v203_eq g (bget g (d7 + 8 * bget g 12 + 5)) st.cur.params r5 rc b0 16777216 (by omega) (by omega)
    rw [← eb] at hv
    have hn1 : (if (if bget g (d6 + bget g (d7 + 8 * bget g 12 + 5) + b) = 3 then
        v203 16777216 g (bget g (d7 + 8 * bget g 12 + 5)) b else 1) = 0 then (1 : UInt64) else 0) =
        b01 (st.cur.params[b0] == .ls && !(hasLs ((st.cur.params.take b0).map some))) := by
      rw [hv]
      by_cases cl : st.cur.params[b0] = .ls
      · rw [ite_eq_left (hw.ls_iff.mpr cl)]; cases hasLs ((st.cur.params.take b0).map some) <;> simp [cl, b01]
      · rw [ite_eq_right (fun x => cl (hw.ls_iff.mp x))]; simp [cl, b01]
    rw [hn1] at hs ⊢
    generalize bget g (d6 + bget g (d7 + 8 * bget g 12 + 5) + b) = wc at hs hw ⊢
    -- the name
    obtain ⟨nm, rest, g3, et, e3, R3, hx, es, hf⟩ := name_free R1 c14
    rw [e3] at hs ⊢
    have hw3 := hw.frame es
    have s32 : bget g 32 = st.sslot.toUInt64 := R1.sslot
    by_cases h21 : bget g3 21 = 0
    · obtain ⟨t, rr, fr, et4, hfr, R4⟩ := ab1_ok R3 hD hx s32 hw3 rfl ea.1 ea.2 (by rw [h12]) (by omega) h21 hs
      simp only at et4
      refine ⟨fr, _, ?_, R4⟩
      simp only [stepF, List.getElem?_eq_getElem hb, et, et4, hf h21]
      exact hfr
    · exfalso; apply hs
      unfold ab1; rw [ite_eq_right h21]; exact stat0 _ (by have := (rep_bounds R3).2.1; omega)
  · rw [ite_eq_right c14] at hs; exact absurd (stat0 _ (by omega)) hs

/-- **task 78** (the counter's pattern) -/
theorem h_armCnt {h ts : Buf} {st : St} {stp : Bool} {b0 : Nat} {fs : List Frame} (r : Rep h ts st (.armCnt stp b0 :: fs)) (hD : inDefF fs = true)
    (hs : bget (step h) 0 ≠ 0) : ∃ fr st', stepF (.armCnt stp b0) st = some (fr, st') ∧ Rep (step h) ts st' (fr ++ fs) := by
  cases stp
  · exact h_armCnt0 r hD hs
  · exact h_armCnt1 r hD hs

end ParInv
