/- Nano/Parser/ParInvIte: Layer-3 handler `mkIte c` (task 9, v111), box C: the IF node over (lhs, rhs, then, else);
side condition from B's WF: no flatten frame pending. -/
import Nano.Parser.ParInvLetEnd
namespace ParInv
open C BufL ParSpec ParRun

theorem b01_or (p q : Bool) : b01 p ||| b01 q = b01 (p || q) := by cases p <;> cases q <;> rfl

theorem h_mkIte {h ts : Buf} {st : St} {c : Nat} {fs : List Frame} (r : Rep h ts st (.mkIte c :: fs))
    (hnf : fs.all (fun f => !f.isFlat)) (hs : bget (step h) 0 ≠ 0) :
    ∃ k st', stepF (.mkIte c) st = some (k, st') ∧ Rep (step h) ts st' (k ++ fs) := by
  obtain ⟨E, ea, R1⟩ := rep_pop r (by simp [inDefF, Frame.isDefs])
  simp only [FrameArgs] at ea
  generalize (taskAt h fs.length).a = a at E ea
  generalize (taskAt h fs.length).b = b at E
  have ea' : a = c.toUInt64 := by rw [← ea]; simp
  have hc : c < 2 ^ 64 := by rw [← ea]; exact a.toNat_lt
  subst ea'
  generalize hh : bset h 5 fs.length.toUInt64 = h1 at E R1
  obtain ⟨hn7, hl, har⟩ := rep_bounds R1
  have rA := R1.arena
  have h8le : (bget h1 8).toNat ≤ 4096 := by rw [rA.nVals]; exact rA.valsLe
  generalize e4 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 4) + 3) = cA
  generalize e3 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 3) + 3) = cB
  generalize e2 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 2) + 3) = cT
  generalize e1 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 1) + 3) = cE
  generalize p2 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 2) + 4) = pT
  generalize p1 : bget h1 (d5 + 8 * bget h1 (d3 + bget h1 8 - 1) + 4) = pE
  have ev : step h = (if v216 cA cB = 1 ∨ v216 cA cB = 2 ∨ v216 cA cB = 5 ∨ (16384 < v216 cA cB ∧ v216 cA cB < 16389) then
      if v216 cT cE = 0 then bset h1 0 0 else v5 h1 4 c.toUInt64 0 (v216 cT cE - 1) (pT ||| pE) 4 else bset h1 0 0) := by
    rw [E]; simp only [Frame.code, v96, v111, e4, e3, e2, e1, p2, p1, beq_iff_eq]
    by_cases q1 : v216 cA cB = 1
    · simp [q1, k1]
    by_cases q2 : v216 cA cB = 2
    · simp [q2, k1]
    by_cases q3 : v216 cA cB = 5
    · simp [q3, k1]
    by_cases q4 : 16384 < v216 cA cB
    · by_cases q5 : v216 cA cB < 16389 <;> simp [q1, q2, q3, q4, q5, k1, k0]
    · simp [q1, q2, q3, q4, k0]
  rw [ev] at hs ⊢
  have dead : ∀ g : Buf, g = bset h1 0 0 → bget g 0 ≠ 0 → False := fun g e hg => hg (by rw [e]; exact stat0 _ (by omega))
  by_cases ca : v216 cA cB = 1 ∨ v216 cA cB = 2 ∨ v216 cA cB = 5 ∨ (16384 < v216 cA cB ∧ v216 cA cB < 16389)
  · by_cases ct : ¬ v216 cT cE = 0
    · · rw [ite_eq_left ca, ite_eq_right ct] at hs ⊢
        obtain ⟨_, g2, _⟩ := v5_guards _ _ _ _ _ _ _ (by omega) hs
        have g2' := UInt64.lt_iff_toNat_lt.mp g2
        rw [U64.toNat_add _ _ (by simp; omega)] at g2'
        simp only [show (4 : UInt64).toNat = 4 from rfl, show (1 : UInt64).toNat = 1 from rfl, rA.nVals] at g2'
        obtain ⟨ve, vt, vb, va, rest, evs⟩ : ∃ ve vt vb va rest, st.vals = ve :: vt :: vb :: va :: rest := by
          match hv : st.vals with
          | ve :: vt :: vb :: va :: rest => exact ⟨ve, vt, vb, va, rest, rfl⟩
          | [] => simp [hv] at g2'
          | [_] => simp [hv] at g2'
          | [_, _] => simp [hv] at g2'
          | [_, _, _] => simp [hv] at g2'
        have lk : ∀ k, k < 4 → k < st.vals.length := fun k hk => by rw [evs]; simp; omega
        have oc : ∀ k (hk : k < 4), bget h1 (d3 + bget h1 8 - (k + 1).toUInt64) = opAt h1 (st.vals.length - 1 - k) :=
          fun k hk => opCell rA.nVals rA.valsLe k (lk k hk)
        have fk : ∀ k (hk : k < 4), ∃ ids, RNRep h1 (bget h1 (d3 + bget h1 8 - (k + 1).toUInt64)) (st.vals[k]'(lk k hk)) ids := by
          intro k hk; rw [oc k hk]; exact val_rep rA k (lk k hk)
        obtain ⟨_, rE⟩ := fk 0 (by decide); obtain ⟨_, rT⟩ := fk 1 (by decide)
        obtain ⟨_, rB⟩ := fk 2 (by decide); obtain ⟨_, rA'⟩ := fk 3 (by decide)
        have fE := rE.fields; have fT := rT.fields; have fB := rB.fields; have fA := rA'.fields
        simp only [fld, show ((0 : Nat) + 1).toUInt64 = 1 from rfl, show ((1 : Nat) + 1).toUInt64 = 2 from rfl,
          show ((2 : Nat) + 1).toUInt64 = 3 from rfl, show ((3 : Nat) + 1).toUInt64 = 4 from rfl] at fE fT fB fA
        rw [e1, p1] at fE; rw [e2, p2] at fT; rw [e3] at fB; rw [e4] at fA
        simp only [evs, List.getElem_cons_zero, List.getElem_cons_succ] at fE fT fB fA
        obtain ⟨c1, j1, r1⟩ := v216_join fA.2.2.2.1 fB.2.2.2.1 (by rintro z; rw [z] at ca; revert ca; decide)
        have hc1 : c1 = none ∨ c1 = some .uw ∨ c1 = some .nt ∨ c1 = some .b8 ∨ c1 = some .big ∨ c1 = some .w32 ∨ c1 = some .huge := by
          rcases ca with e | e | e | ⟨e, e'⟩ <;> try rw [e] at r1
          · exact .inl (ShOpt.det' (o' := none) r1 rfl)
          · exact .inr (.inl (ShOpt.det' (o' := some .uw) r1 ShapeCode.uw))
          · exact .inr (.inr (.inl (ShOpt.det' (o' := some .nt) r1 ShapeCode.nt)))
          · have hl := UInt64.lt_iff_toNat_lt.mp e
            have hl' := UInt64.lt_iff_toNat_lt.mp e'
            simp only [show (16384 : UInt64).toNat = 16384 from rfl, show (16389 : UInt64).toNat = 16389 from rfl] at hl hl'
            have lit : ∀ k : UInt64, (v216 cA cB).toNat = k.toNat → v216 cA cB = k := fun k h => UInt64.toNat_inj.mp h
            rcases (by omega : (v216 cA cB).toNat = 16385 ∨ (v216 cA cB).toNat = 16386 ∨ (v216 cA cB).toNat = 16387 ∨ (v216 cA cB).toNat = 16388) with h | h | h | h
            · rw [lit 16385 h] at r1; exact .inr (.inr (.inr (.inl (ShOpt.det' (o' := some .b8) r1 ShapeCode.b8))))
            · rw [lit 16386 h] at r1; exact .inr (.inr (.inr (.inr (.inl (ShOpt.det' (o' := some .big) r1 ShapeCode.big)))))
            · rw [lit 16387 h] at r1; exact .inr (.inr (.inr (.inr (.inr (.inl (ShOpt.det' (o' := some .w32) r1 ShapeCode.w32))))))
            · rw [lit 16388 h] at r1; exact .inr (.inr (.inr (.inr (.inr (.inr (ShOpt.det' (o' := some .huge) r1 ShapeCode.huge))))))
        obtain ⟨w, j2, r2⟩ := v216_join fT.2.2.2.1 fE.2.2.2.1 ct
        rw [fT.2.2.2.2, fE.2.2.2.2, b01_or] at hs ⊢
        obtain ⟨st', em, R2⟩ := rep_v5g R1 hnf 4 4 c 0 w (vt.pend || ve.pend) _ r2 (by decide)
          (fun _ _ => ⟨hc, by decide⟩) (by decide) (by simpa using hs)
        refine ⟨[], st', ?_, by simpa using R2⟩
        simp only [stepF, evs, j1, j2, hc1, ite_true]
        rw [em]; rfl
    · rw [ite_eq_left ca, ite_eq_left (Decidable.of_not_not ct)] at hs; exact (dead _ rfl hs).elim
  · rw [ite_eq_right ca] at hs; exact (dead _ rfl hs).elim

end ParInv
