/- Nano/Parser/ParInvMkPair: task 42 `mkPair` (v107: two settled operands → pair interning v10, then a tuple node v5).
Also: status 0 is absorbing for `v2` / `v5` (their writes never hit cell 0). -/
import Nano.Parser.ParInvPair
import Nano.Parser.ParInvIte
namespace ParInv
open C BufL ParSpec ParRun

theorem v2_stat : ∀ (N : Nat) (h : Buf) (j z c : UInt64), bget h 0 = 0 → bget (v2 N h j z c) 0 = 0
  | 0, h, j, z, c, h0 => bget_bset_zero h
  | N + 1, h, j, z, c, h0 => by
    rw [v2]
    by_cases c0 : c = 0
    · simp [c0, h0]
    · simp only [c0, beq_iff_eq, ite_false]
      apply v2_stat N _ _ _ _
      rw [bget_bset_other _ _ _ _ ?_, h0]
      generalize bget h (d3 + j) = x
      simp only [d5, UInt64.toNat_add, UInt64.toNat_mul]
      simp; omega

theorem v5_stat (h : Buf) (c a b w t n : UInt64) (h0 : bget h 0 = 0) : bget (v5 h c a b w t n) 0 = 0 := by
  unfold v5
  by_cases g1 : bget h 9 < d13
  · by_cases g2 : n < bget h 8 + 1
    · by_cases g3 : bget h 8 - n < d4
      · simp only [g1, g2, g3, ite_true]
        have z1 := UInt64.lt_iff_toNat_lt.mp g1
        have j1 := UInt64.lt_iff_toNat_lt.mp g3
        simp only [d13, d4, show (16384 : UInt64).toNat = 16384 from rfl, show (4096 : UInt64).toNat = 4096 from rfl] at z1 j1
        have ne : ∀ k : UInt64, k.toNat < 7 → (d5 + 8 * bget h 9 + k).toNat ≠ (0 : UInt64).toNat := by
          intro k hk; simp only [d5, UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
        have nj : (d3 + (bget h 8 - n)).toNat ≠ (0 : UInt64).toNat := by
          simp only [d3, UInt64.toNat_add]; simp; omega
        rw [bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ (by decide), bget_bset_other _ _ _ _ nj]
        have hb : ∀ g : Buf, bget g 0 = 0 → bget (if n == 0 then g else v2 16777216 g (bget h 8 - n) (bget h 9) (n - 1)) 0 = 0 := by
          intro g g0; split
          · exact g0
          · exact v2_stat _ _ _ _ _ g0
        apply hb
        rw [bget_bset_other _ _ _ _ (ne 6 (by decide)), bget_bset_other _ _ _ _ (ne 5 (by decide)), bget_bset_other _ _ _ _ (ne 4 (by decide)),
          bget_bset_other _ _ _ _ (ne 3 (by decide)), bget_bset_other _ _ _ _ (ne 2 (by decide)), bget_bset_other _ _ _ _ (ne 1 (by decide)),
          bget_bset_other _ _ _ _ (by simpa using ne 0 (by decide)), h0]
      · simp only [g1, g2, g3, ite_true, ite_false]; exact bget_bset_zero h
    · simp only [g1, g2, ite_true, ite_false]; exact bget_bset_zero h
  · simp only [g1, ite_false]; exact bget_bset_zero h

/-! ## task 42: `mkPair` (v107) -/
theorem h_mkPair {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st (.mkPair :: fs))
    (hnf : fs.all (fun f => !f.isFlat)) (hv2 : 2 ≤ st.vals.length)
    (hc20 : ∀ v ∈ st.vals, cw v.sh < 2 ^ 20) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF .mkPair st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, _, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  generalize (taskAt h fs.length).a = a at E
  generalize (taskAt h fs.length).b = b at E
  generalize hh : bset h 5 fs.length.toUInt64 = h1 at E R1
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  have rA := R1.arena
  have h8le : (bget h1 8).toNat ≤ 4096 := by rw [rA.nVals]; exact rA.valsLe
  generalize e2 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 2) + 3) = cX
  generalize e1 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 1) + 3) = cY
  generalize f2 : (if cX = 0 then 1 else cX) = dX
  generalize f1 : (if cY = 0 then 1 else cY) = dY
  generalize p2 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 2) + 4) = pX
  generalize p1 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 1) + 4) = pY
  have ev : step h = (if pX == 0 then if pY == 0 then
      v5 (v10 16777216 h1 dX dY 0) 6 2 0 (bget (v10 16777216 h1 dX dY 0) 25) 0 2 else bset h1 0 0 else bset h1 0 0) := by
    rw [E]; simp only [Frame.code, v96, v107, e2, e1, p2, p1, beq_iff_eq, f2, f1]; rfl
  rw [ev] at hs ⊢
  obtain ⟨vy, vx, rest, evs⟩ : ∃ vy vx rest, st.vals = vy :: vx :: rest := by
    match hv : st.vals with
    | vy :: vx :: rest => exact ⟨vy, vx, rest, rfl⟩
    | [] => simp [hv] at hv2
    | [_] => simp [hv] at hv2
  have lk : ∀ k, k < 2 → k < st.vals.length := fun k hk => by rw [evs]; simp; omega
  have fk : ∀ k (hk : k < 2), ∃ ids, RNRep h1 (bget h1 (d3 + bget h1 8 - (k + 1).toUInt64)) (st.vals[k]'(lk k hk)) ids := by
    intro k hk; rw [opCell rA.nVals rA.valsLe k (lk k hk)]; exact val_rep rA k (lk k hk)
  obtain ⟨_, rY⟩ := fk 0 (by decide); obtain ⟨_, rX⟩ := fk 1 (by decide)
  have fY := rY.fields; have fX := rX.fields
  simp only [fld, show ((0 : Nat) + 1).toUInt64 = 1 from rfl, show ((1 : Nat) + 1).toUInt64 = 2 from rfl] at fY fX
  rw [e1, p1] at fY; rw [e2, p2] at fX
  simp only [evs, List.getElem_cons_zero, List.getElem_cons_succ] at fY fX
  have sX : ShapeCode h1 dX (vx.sh.getD .uw) := by rw [← f2]; exact fX.2.2.2.1.toUw
  have sY : ShapeCode h1 dY (vy.sh.getD .uw) := by rw [← f1]; exact fY.2.2.2.1.toUw
  have hX : (vx.sh.getD .uw).width = cw vx.sh := by cases vx.sh <;> rfl
  have hY : (vy.sh.getD .uw).width = cw vy.sh := by cases vy.sh <;> rfl
  have hlw : (vx.sh.getD .uw).width < 2 ^ 20 := by rw [hX]; exact hc20 vx (by rw [evs]; simp)
  have hrw : (vy.sh.getD .uw).width < 2 ^ 20 := by rw [hY]; exact hc20 vy (by rw [evs]; simp)
  generalize hl : vx.sh.getD .uw = l at sX hlw
  generalize hr : vy.sh.getD .uw = rr at sY hrw
  have dead : bget (bset h1 0 0) 0 = 0 := bget_bset_zero h1
  cases hpx : vx.pend
  · cases hpy : vy.pend
    · have zx : pX = 0 := by rw [fX.2.2.2.2, hpx]; rfl
      have zy : pY = 0 := by rw [fY.2.2.2.2, hpy]; rfl
      simp only [zx, zy, beq_self_eq_true, ite_true] at hs ⊢
      have hs2 : bget (v10 16777216 h1 dX dY 0) 0 ≠ 0 := fun z => hs (v5_stat _ _ _ _ _ _ _ z)
      obtain ⟨nl, nr, hsum, R2⟩ := rep_intern R1 dX dY l rr sX sY hlw hrw hs2
      have w2 : ShOpt (v10 16777216 h1 dX dY 0) (bget (v10 16777216 h1 dX dY 0) 25) (some (.p l rr)) :=
        R2.ty _ rfl
      obtain ⟨st', em, R3⟩ := rep_v5g R2 hnf 2 6 2 0 (some (.p l rr)) false _ w2 (by decide) (fun _ _ => ⟨by decide, by decide⟩)
        (by decide) hs
      refine ⟨[], st', ?_, R3⟩
      simp only [stepF, evs, hl, hr, hpx, hpy, Bool.or_false, Bool.false_eq_true, ite_false, nl, nr, or_self,
        show ¬ 2 ^ 20 ≤ l.width + rr.width by omega]
      rw [show (vy :: vx :: rest) = st.vals from evs.symm, em]; rfl
    · have zy : pY = 1 := by rw [fY.2.2.2.2, hpy]; rfl
      have zx : pX = 0 := by rw [fX.2.2.2.2, hpx]; rfl
      simp only [zx, zy, beq_self_eq_true, ite_true] at hs; exact absurd dead (by simpa using hs)
  · have zx : pX = 1 := by rw [fX.2.2.2.2, hpx]; rfl
    simp only [zx] at hs; exact absurd dead (by simpa using hs)

end ParInv
