/- Nano/Parser/ParInvMkPair: task 42 `mkPair` (v107: two settled operands → pair interning v10, then a tuple node v5).
Also: status 0 is absorbing for `v2` / `v5` (their writes never hit cell 0). -/
import Nano.Parser.ParInvPair
import Nano.Parser.ParInvIte
namespace ParInv
open C BufL ParSpec ParRun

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
  generalize f2 : (if cX = 0 then 1 else if cX = 16385 then 1 else if cX = 16387 then 1 else cX) = dX
  generalize f1 : (if cY = 0 then 1 else if cY = 16385 then 1 else if cY = 16387 then 1 else cY) = dY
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
  have sX : ShapeCode h1 dX (uwS vx.sh) := by
    rw [← f2, show (if cX = 0 then (1 : UInt64) else if cX = 16385 then 1 else if cX = 16387 then 1 else cX) = (if cX = 0 ∨ cX = 16385 ∨ cX = 16387 then 1 else cX) by by_cases a : cX = 0 <;> by_cases b : cX = 16385 <;> by_cases d : cX = 16387 <;> simp [a, b, d]]
    exact fX.2.2.2.1.toUw
  have sY : ShapeCode h1 dY (uwS vy.sh) := by
    rw [← f1, show (if cY = 0 then (1 : UInt64) else if cY = 16385 then 1 else if cY = 16387 then 1 else cY) = (if cY = 0 ∨ cY = 16385 ∨ cY = 16387 then 1 else cY) by by_cases a : cY = 0 <;> by_cases b : cY = 16385 <;> by_cases d : cY = 16387 <;> simp [a, b, d]]
    exact fY.2.2.2.1.toUw
  have hX : (uwS vx.sh).width = cw vx.sh := (by unfold uwS; split <;> simp_all [cw, Sh.width])
  have hY : (uwS vy.sh).width = cw vy.sh := (by unfold uwS; split <;> simp_all [cw, Sh.width])
  have hlw : (uwS vx.sh).width < 2 ^ 20 := by rw [hX]; exact hc20 vx (by rw [evs]; simp)
  have hrw : (uwS vy.sh).width < 2 ^ 20 := by rw [hY]; exact hc20 vy (by rw [evs]; simp)
  generalize hl : uwS vx.sh = l at sX hlw
  generalize hr : uwS vy.sh = rr at sY hrw
  have dead : bget (bset h1 0 0) 0 = 0 := bget_bset_zero h1
  cases hpx : vx.pend
  · cases hpy : vy.pend
    · have zx : pX = 0 := by rw [fX.2.2.2.2, hpx]; rfl
      have zy : pY = 0 := by rw [fY.2.2.2.2, hpy]; rfl
      simp only [zx, zy, beq_self_eq_true, ite_true] at hs ⊢
      have hs2 : bget (v10 16777216 h1 dX dY 0) 0 ≠ 0 := fun z => hs (v5_stat _ _ _ _ _ _ _ z)
      obtain ⟨hsum, R2⟩ := rep_intern R1 dX dY l rr sX sY hlw hrw hs2
      have w2 : ShOpt (v10 16777216 h1 dX dY 0) (bget (v10 16777216 h1 dX dY 0) 25) (some (.p l rr)) :=
        R2.ty _ rfl
      obtain ⟨st', em, R3⟩ := rep_v5g R2 hnf 2 6 2 0 (some (.p l rr)) false _ w2 (by decide) (fun _ _ => ⟨by decide, by decide⟩)
        (by decide) hs
      refine ⟨[], st', ?_, R3⟩
      simp only [stepF, evs, hl, hr, hpx, hpy, Bool.or_false, Bool.false_eq_true, ite_false,
        show ¬ 2 ^ 20 ≤ l.width + rr.width by omega]
      rw [show (vy :: vx :: rest) = st.vals from evs.symm, em]; rfl
    · have zy : pY = 1 := by rw [fY.2.2.2.2, hpy]; rfl
      have zx : pX = 0 := by rw [fX.2.2.2.2, hpx]; rfl
      simp only [zx, zy, beq_self_eq_true, ite_true] at hs; exact absurd dead (by simpa using hs)
  · have zx : pX = 1 := by rw [fX.2.2.2.2, hpx]; rfl
    simp only [zx] at hs; exact absurd dead (by simpa using hs)

end ParInv
