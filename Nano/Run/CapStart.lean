/- Opus box E: the start code at the capacity exit: setup, then main's kinded semantics fails with `cap` ⇒ the run
reaches the cap stub (word 6) with main's invariant, the start registers kept. -/
import Nano.Run.CapProg
import Nano.Run.StartAllS
namespace Templates
open CallProbe SimW

theorem start_capX {KL : LayW} {fk : Fail} {tg : Nat} {C : List J} {S w hb E0 : Nat} {IG : St → Prop} {Sd : SemDX}
    (hC : C.all dstOk = true) (h0 : At C 0 (stubJ S)) (hS : At C S (startJ S w)) (hM : CapD fk tg KL C w 0 IG hb E0 Sd)
    (s0 : St) (z0 : s0.x 0 = 0) (hhb : hb = (s0.x 12).toNat + 16) (ha8 : (s0.x 12).toNat % 8 = 0)
    (hE0 : ((s0.x 2 >>> 3) <<< 3).toNat = E0 + 8) (hroom : hb + 224 ≤ E0) (hE62 : E0 < 2 ^ 62)
    (hret0 : s0.b + s0.lo (S + 14) < 2 ^ 64) (hret : s0.b + s0.lo (S + 15) < 2 ^ 64)
    (hIG : ∀ s1, Entry s0 s1 S E0 → IG s1) (hSd : Sd [] E0 (startH hb) = .error fk)
    (hlo : KL.lo ≤ (s0.x 12).toNat) (hhi : E0 + 8 ≤ KL.hi) (hbase : s0.b = KL.base) (hE8 : E0 % 8 = 0)
    (hCl : S + 43 ≤ C.length) (hC18 : C.length < 2 ^ 18) (hwl : w < C.length) :
    ∃ s2, SStarX KL C (0, s0) (tg, s2) ∧ IG s2 ∧ s2.x 0 = 0 ∧ (∀ j, keepR j = true → s2.x j = s0.x j) ∧ s2.b = s0.b := by
  subst hhb
  have l12 := (s0.x 12).toNat_lt
  have e0 : (UInt64.ofNat E0).toNat = E0 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s1, h1, en⟩ := start_setupX (K := KL) h0 hS s0 hE0 z0 hE62 hroom ⟨by omega, hhi, hE8⟩ (fun i hi => ⟨by omega, by omega, by omega⟩) hbase hret0 hCl hC18 hwl
  have b1 : s1.b = s0.b := by rw [h1.star.b]
  have w1 : s1.lo = s0.lo := St.w_eq h1.star.w
  have R1 : HRel ((s0.x 12).toNat + 16) s1 (startH ((s0.x 12).toNat + 16)) := en.rel ha8 hroom hE62
  obtain ⟨s2, h2, I2, z2⟩ := hM.cap s1 [] _ (S + 15) (hIG s1 en) en.x0 R1 rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by rw [en.x31]; omega) hE62 (by rw [en.x1, b1, w1]) (by rw [b1, w1]; exact hret)
    (by omega) (by omega) (by rw [b1, hbase]) (by rw [en.x31]; omega) (startH_al (by omega))
    (by rw [en.x31, e0]; exact hSd)
  have h12 := h1.trans h2
  exact ⟨s2, h12, I2, z2, fun j hj => star_keep hC h12.star hj, h12.star.b⟩

end Templates
