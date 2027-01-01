/- EVS P7 (Opus box E): **Gen's program as a safe J run** (target-independent).  `gen_runS`: on g41 success, the emitted program C (stubs ++ def
templates ++ start code) runs from word 0 as a SafeX J run to the host's return address with main's buffer bytes at a3;
a target turns it into machine steps (`JT.gsim`). -/
import Nano.Run.GenRun
import Nano.Run.EVSProg
import Nano.Run.StartAllS
import Nano.Run.TmGood
import Nano.Run.CapStart
namespace Templates
open CallProbe C GenRef ParSpec

theorem At_app3 (a b c : List J) : At (a ++ b ++ c) (a.length + b.length) c := fun i hi => by
  rw [List.getElem?_append_right (by simp)]; simp

/-- the facts about a program `C` and its runs that a routine's proof may use: the invariant `IG` of all defs, the allocator's two routines in their places, room for
the program and its return addresses -/
structure Host (KL : SimW.LayW) (C : List J) (IG : St → Prop) (hb E0 : Nat) : Prop where
  ig : IGOK hb E0 IG
  e62 : E0 < 2 ^ 62
  link : ∀ s, IG s → LinkOK C s
  len : C.length < 2 ^ 18
  six : 6 < C.length
  alloc : Routines C
  hb2k : 2048 ≤ hb

/-- the program runs from its start to word `tg`, with the caller's registers in their places, as a stop needs them (`exitT`) -/
def StopAt (KL : SimW.LayW) (C : List J) (s0 : St) (tg : Nat) : Prop :=
  ∃ s2, SimW.SStarX KL C (0, s0) (tg, s2) ∧ s2.m (s0.x 12).toNat = s0.x 1 ∧ s2.m ((s0.x 12).toNat + 8) = s0.x 8 ∧ s2.x 0 = 0 ∧
    (∀ j, keepR j = true → s2.x j = s0.x j) ∧ s2.b = s0.b

/-- the same for a stop of kind `fk`: a Nat of 2^64 or more has its status in a0 already -/
def StopK (fk : Fail) (KL : SimW.LayW) (C : List J) (s0 : St) (tg : Nat) : Prop :=
  ∃ s2, SimW.SStarX KL C (0, s0) (tg, s2) ∧ s2.m (s0.x 12).toNat = s0.x 1 ∧ s2.m ((s0.x 12).toNat + 8) = s0.x 8 ∧ Z0 fk s2 ∧
    (∀ j, keepR j = true → s2.x j = s0.x j) ∧ s2.b = s0.b
theorem StopK.stopAt {fk : Fail} {KL : SimW.LayW} {C : List J} {s0 : St} {tg : Nat} (h : StopK fk KL C s0 tg) : StopAt KL C s0 tg := by
  obtain ⟨s2, a, b, c, z, d⟩ := h; exact ⟨s2, a, b, c, z.1, d⟩

/-- **a program whose defs do what `semAt` says, from its start**: `C` has the stubs at 0, the start code at S and every def at its word, or, for a def in `ov`, a
routine that does what `ov` says -/
theorem prog_runS {ds : List DefA} {C : List J} {S n : Nat} {T : Buf} {ov : Nat → Option HandRun} {s0 : St} {inp : Nat → UInt64} {P : PC}
    (hPd : pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) inp T ov = P)
    (hinp : ∀ i, i < (s0.x 11).toNat → lbm s0.m ((s0.x 10).toNat + i) = inp i) (hn : 0 < n)
    (hc18 : C.length < 2 ^ 18) (A0 : At C 0 (stubJ S)) (AS : At C S (startJ S (P.T (n - 1)))) (lC : S + 43 ≤ C.length) (h45 : stubN ≤ S) (hok : C.all dstOk = true)
    (np : (dA ds (n - 1)).npw = 0) (nr : (dA ds (n - 1)).nres = 1) (htl : ∀ k, k < n → P.T k < C.length)
    (hAt : ∀ k, k < n → ov k = none → At C (P.T k) (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres))
    (hov : ∀ k g KL IG E0, k < n → ov k = some g → Host KL C IG P.hb E0 → DefO KL C (P.T k) (dA ds k).npw (dA ds k).nres IG P.hb E0 (oD (g.run P.hb)) (g.run P.hb))
    (hopv : ∀ k, k < n → OpV (dA ds k).body)
    (hbd : ∀ j, j < n → (dA ds j).npw < 251 ∧ (dA ds j).nslots < 251 ∧ (dA ds j).nres < 251 ∧ (dA ds j).npw ≤ (dA ds j).nslots)
    (hpk : ∀ k, k < n → ScV (scAt P ds k) (dA ds k).body → OkV (scAt P ds k) (dA ds k).body ∧ wd (scAt P ds k) (dA ds k).body = (dA ds k).nres ∧ Dp (scAt P ds k) (dA ds k).body ≤ 250)
    (KL : SimW.LayW) (hpar : ∀ k, k < n → ScV (scAt P ds k) (dA ds k).body ∧ ∀ j, rd (dA ds k).body j → j < (dA ds k).npw)
    (E0 : Nat) (hE0 : ((s0.x 2 >>> 3) <<< 3).toNat = E0 + 8) (z0 : s0.x 0 = 0) (ha8 : (s0.x 12).toNat % 8 = 0) (h2k : 2048 ≤ (s0.x 12).toNat)
    (hroom : (s0.x 12).toNat + 240 ≤ E0) (hE62 : E0 < 2 ^ 62) (hcb : LinkOK C s0) (hin63 : (s0.x 10).toNat + (s0.x 11).toNat < 2 ^ 63)
    (hin : (s0.x 10).toNat + (s0.x 11).toNat ≤ (s0.x 12).toNat ∨ E0 + 8 ≤ (s0.x 10).toNat) (hlo : KL.lo ≤ (s0.x 12).toNat) (hhi : E0 + 8 ≤ KL.hi) (hbase : s0.b = KL.base)
    (hinw : ∀ i, i < (s0.x 11).toNat → SimW.bok KL ((s0.x 10).toNat + i)) :
         (∀ vs H', semAt P ds (n - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = some (vs, H') →
         ∀ (N : UInt64) (bs : Nat → UInt64), H'.m (vs.getD 0 0).toNat = some N →
         (s0.x 12).toNat + 16 ≤ (vs.getD 0 0).toNat → (vs.getD 0 0).toNat + 16 + 8 * N.toNat ≤ H'.top →
         (∀ i, i < N.toNat → H'.m ((vs.getD 0 0).toNat + 16 + 8 * i) = some (bs i)) →
         (N.toNat ≤ (s0.x 14).toNat → (s0.x 13).toNat + N.toNat < 2 ^ 64 →
         ((s0.x 13).toNat + N.toNat ≤ (s0.x 12).toNat ∨ E0 ≤ (s0.x 13).toNat) →
         (∀ i, i < N.toNat → SimW.sok KL ((s0.x 13).toNat + i)) →
         ∃ s3, SimW.SStarX KL C (0, s0) (S + 37, s3) ∧ C[S + 37]? = some (.jalr 0 1) ∧ (∀ j, keepR j = true → s3.x j = s0.x j) ∧ s3.b = s0.b ∧ s3.x 1 = s0.x 1 ∧
           s3.x 8 = s0.x 8 ∧ s3.x 10 = 0 ∧ s3.x 11 = N ∧
           (∀ i, i < N.toNat → lbm s3.m ((s0.x 13).toNat + i) = bs i &&& 255)) ∧
         ((s0.x 14).toNat < N.toNat → StopAt KL C s0 (S + 38))) ∧
         (∀ fk, fk ≠ .stuck → semAtF P ds (n - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = .error fk →
         ∃ s2, SimW.SStarX KL C (0, s0) (stubW fk, s2) ∧ s2.m (s0.x 12).toNat = s0.x 1 ∧
           s2.m ((s0.x 12).toNat + 8) = s0.x 8 ∧ Z0 fk s2 ∧ (∀ j, keepR j = true → s2.x j = s0.x j) ∧ s2.b = s0.b) := by
  have hE8 : E0 % 8 = 0 := by
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight] at hE0; simp at hE0; omega
  have hPhb : P.hb = (s0.x 12).toNat + 16 := by rw [← hPd]; rfl
  have hPc : P.c29 = s0.x 11 := by rw [← hPd]; rfl
  have hPi : P.inp = inp := by rw [← hPd]; rfl
  have hPo : P.ov = ov := by rw [← hPd]; rfl
  have hPk : P.κ = 268435456 := by rw [← hPd]; rfl
  have hwl : P.T (n - 1) < C.length := htl _ (by omega)
  have hIGe : ∀ s1, Entry s0 s1 S E0 → IGs s0 inp E0 s1 := fun s1 en => ⟨en.x28, en.x29, fun i hi => by
        rw [en.m]
        have := Nat.mod_lt ((s0.x 10).toNat + i) (show 8 > 0 by omega)
        exact (lbm_eq (by rw [initM_out _ (by omega), upd_other _ _ (by omega), upd_other _ _ (by omega), upd_other _ _ (by omega)])).trans (hinp i hi),
      by rw [en.m, initM_out _ (by omega), upd_other _ _ (by omega), upd_same], by rw [en.m, initM_out _ (by omega), upd_same], en.b, en.ly, by rw [en.m, initM_out _ (by omega), upd_other _ _ (by omega), upd_other _ _ (by omega), upd_same]⟩
  have hHo : Host KL C (IGs s0 inp E0) P.hb E0 := {
    ig := by rw [hPhb]; exact IGs_ok s0 _ E0 hE8 (by omega) hin
    e62 := hE62
    link := fun s hs n off h => by rw [hs.2.2.2.2.2.1, St.w_eq hs.2.2.2.2.2.2.1]; exact hcb n off h
    len := hc18
    six := by omega
    alloc := stub_routines A0
    hb2k := by rw [hPhb]; omega }
  have hO := gen_defs_runV P ds C (IGs s0 inp E0) E0 (s0.x 10) KL n hHo.ig hE62 hHo.link
    (fun s hs => by rw [hPc, hPi]; exact ⟨hs.1, hs.2.1, hs.2.2.1, hin63⟩)
    (fun s hs i hi => by rw [hs.1, hs.2.1] at *; exact hinw i hi) hc18 hHo.six hHo.alloc
    (by rw [hPk]; decide) hHo.hb2k htl (fun k hk ho => hAt k hk (by rw [← hPo]; exact ho))
    (fun k g hk ho => hov k g KL _ E0 hk (by rw [← hPo]; exact ho) hHo)
    (fun k hk => by
      obtain ⟨a3, a4⟩ := hpar k hk
      obtain ⟨b1, b2, dp⟩ := hpk k hk a3
      obtain ⟨c1, c2, c3, c4⟩ := hbd k hk
      exact ⟨by omega, c4, b1, b2, a4, hopv k hk, c2, c3, dp⟩) (n - 1) (by omega)
  have hM := hO.ok
  rw [np, nr] at hM
  refine ⟨fun vs H' hSd N bs hN hPb hPN hbs => ?_, fun fk hk hSd => ?_⟩
  rotate_left
  · -- the capacity exit
    have hMc := hO.fail fk hk
    rw [np] at hMc
    obtain ⟨s2, h2, I2, z2, k2, b2⟩ := start_capX (KL := KL) hok A0 AS hMc s0 z0 hPhb ha8 hE0
      (by rw [hPhb]; exact hroom) hE62 (hcb (S + 13) _ (by have := AS 13 (by simp [startJ]); simpa [startJ] using this)) (hcb (S + 14) _ (by have := AS 14 (by simp [startJ]); simpa [startJ] using this)) hIGe (by rw [hPhb]; exact hSd) hlo hhi hbase hE8
      (by omega) hc18 hwl
    exact ⟨s2, h2, I2.2.2.2.1, I2.2.2.2.2.1, z2, k2, b2⟩
  obtain ⟨hA, hL⟩ := start_runX (KL := KL) hok A0 AS hM s0 z0 hPhb ha8 hE0 (by rw [hPhb]; exact hroom) hE62 (hcb (S + 13) _ (by have := AS 13 (by simp [startJ]); simpa [startJ] using this)) (hcb (S + 14) _ (by have := AS 14 (by simp [startJ]); simpa [startJ] using this))
    hIGe
    (fun s hs => ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩) (by rw [hPhb]; exact hSd) hN (by rw [hPhb]; exact hPb) hPN hbs hlo hhi hbase hE8 (by omega) hc18
    hwl
  refine ⟨fun hfit hQ hout hwO => ?_, fun hlong => ?_⟩
  · obtain ⟨s3, h3, c31, r1, r2, r3, r4, r5, r6⟩ := hA hfit hQ hout hwO
    exact ⟨s3, h3, c31, fun j hj => star_keep hok h3.star hj, r1, r2, r3, r4, r5, r6⟩
  · obtain ⟨s3, h3, m1, m2, z⟩ := hL hlong
    exact ⟨s3, h3, m1, m2, z, fun j hj => star_keep hok h3.star hj, h3.star.b⟩

theorem gen_runS (c : List UInt8) (ds : List DefA) (hXl : (serialize ds).length < 2 ^ 31)
    (h : g41 c (serialize ds) ≠ []) (hdb : ∀ d ∈ ds, DB d)
    (s0 : St) (inp : Nat → UInt64) (hinp : ∀ i, i < (s0.x 11).toNat → lbm s0.m ((s0.x 10).toNat + i) = inp i) :
    ∃ hs T o, DefsC (serialize ds) g_999 bnew 1 (g34 bnew g_999) hs T (serialize ds).length o ∧ hs ≠ [] ∧
      (
        let P := pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) inp T
        let D := defsJ P ds 0 hs.length
        let C := stubJ (stubN + D.length) ++ D ++ startJ (stubN + D.length) (P.T (hs.length - 1))
        g41 c (serialize ds) = g40 16777216 c (C.map encG) 0 [] ∧ C.length < 2 ^ 18 ∧ At C 0 (stubJ (stubN + D.length)) ∧
        At C (stubN + D.length) (startJ (stubN + D.length) (P.T (hs.length - 1))) ∧ stubN + D.length + 43 ≤ C.length ∧
        ((∀ k, k < hs.length → ScV (scAt P ds k) (dA ds k).body) → GL C) ∧
        ∀ KL : SimW.LayW, ((∀ k, k < hs.length → ScV (scAt P ds k) (dA ds k).body ∧ ∀ j, rd (dA ds k).body j → j < (dA ds k).npw) →
         ∀ E0, ((s0.x 2 >>> 3) <<< 3).toNat = E0 + 8 → s0.x 0 = 0 → (s0.x 12).toNat % 8 = 0 → 2048 ≤ (s0.x 12).toNat →
         (s0.x 12).toNat + 240 ≤ E0 → E0 < 2 ^ 62 → LinkOK C s0 →
         (s0.x 10).toNat + (s0.x 11).toNat < 2 ^ 63 →
         ((s0.x 10).toNat + (s0.x 11).toNat ≤ (s0.x 12).toNat ∨ E0 + 8 ≤ (s0.x 10).toNat) →
         KL.lo ≤ (s0.x 12).toNat → E0 + 8 ≤ KL.hi → s0.b = KL.base →
         (∀ i, i < (s0.x 11).toNat → SimW.bok KL ((s0.x 10).toNat + i)) →
         (∀ vs H', semAt P ds (hs.length - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = some (vs, H') →
         ∀ (N : UInt64) (bs : Nat → UInt64), H'.m (vs.getD 0 0).toNat = some N →
         (s0.x 12).toNat + 16 ≤ (vs.getD 0 0).toNat → (vs.getD 0 0).toNat + 16 + 8 * N.toNat ≤ H'.top →
         (∀ i, i < N.toNat → H'.m ((vs.getD 0 0).toNat + 16 + 8 * i) = some (bs i)) →
         (N.toNat ≤ (s0.x 14).toNat → (s0.x 13).toNat + N.toNat < 2 ^ 64 →
         ((s0.x 13).toNat + N.toNat ≤ (s0.x 12).toNat ∨ E0 ≤ (s0.x 13).toNat) →
         (∀ i, i < N.toNat → SimW.sok KL ((s0.x 13).toNat + i)) →
         ∃ s3, SimW.SStarX KL C (0, s0) (stubN + D.length + 37, s3) ∧ C[stubN + D.length + 37]? = some (.jalr 0 1) ∧ (∀ j, keepR j = true → s3.x j = s0.x j) ∧ s3.b = s0.b ∧ s3.x 1 = s0.x 1 ∧
           s3.x 8 = s0.x 8 ∧ s3.x 10 = 0 ∧ s3.x 11 = N ∧
           (∀ i, i < N.toNat → lbm s3.m ((s0.x 13).toNat + i) = bs i &&& 255)) ∧
         ((s0.x 14).toNat < N.toNat → StopAt KL C s0 (stubN + D.length + 38))) ∧
         (∀ fk, fk ≠ .stuck → semAtF P ds (hs.length - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = .error fk →
         ∃ s2, SimW.SStarX KL C (0, s0) (stubW fk, s2) ∧ s2.m (s0.x 12).toNat = s0.x 1 ∧
           s2.m ((s0.x 12).toNat + 8) = s0.x 8 ∧ Z0 fk s2 ∧ (∀ j, keepR j = true → s2.x j = s0.x j) ∧ s2.b = s0.b))) := by
  obtain ⟨hs, T, o, hD, hne, hr⟩ := gen_C c ds hXl h hdb ((s0.x 12).toNat + 16) (s0.x 11) inp
  refine ⟨hs, T, o, hD, hne, ?_⟩
  obtain ⟨hg, np, nr, hcl, hopv, hbd, hTp, hpk⟩ := hr
  refine ⟨hg, by simp [stubJ_len, startJ, exitT]; omega, fun i hi => by rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hi],
    At.cast (At_app3 _ _ _) (by simp [stubJ_len]), by simp [stubJ_len, startJ, exitT]; omega,
    fun hsc => (prog_good _ ds _ _ hs.length (fun k hk => by
      obtain ⟨c1, c2, c3, c4⟩ := hbd k hk
      exact ⟨c2, c4, c3, hsc k hk, hopv k hk⟩)), ?_⟩
  intro KL hpar E0 hE0 z0 ha8 h2k hroom hE62 hcb hin63 hin hlo hhi hbase hinw
  generalize hPd : pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) inp T = P at *
  generalize hDd : defsJ P ds 0 hs.length = D at *
  generalize hCd : stubJ (stubN + D.length) ++ D ++ startJ (stubN + D.length) (P.T (hs.length - 1)) = C at *
  have AC : At C 0 C := fun i _ => by simp
  have AD : At C (g34 bnew g_999).length D := by
    rw [g34_len]; rw [← hCd] at AC ⊢; exact AC.left.right
  have at_ : ∀ k, k < hs.length → At C (P.T k) (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres) := fun k hk => by
    have := At_defsJ hs.length 0 (g34 bnew g_999).length (by rw [hDd]; exact AD) (fun j hj => by rw [Nat.zero_add]; exact hTp j hj) k hk
    rwa [Nat.zero_add] at this
  refine prog_runS hPd hinp (List.length_pos_iff.mpr hne) (by rw [← hCd]; simp [stubJ_len, startJ, exitT]; omega) (by rw [← hCd] at AC ⊢; exact AC.left.left)
    (by rw [← hCd] at AC ⊢; exact At.cast (At.right AC) (by simp; rfl)) (by rw [← hCd]; simp [stubJ_len, startJ, exitT]; omega) (Nat.le_add_right _ _) ?_ np nr
    (fun k hk => ?_) (fun k hk _ => at_ k hk) (fun _ _ _ _ _ _ h => nomatch h) hopv hbd hpk
    KL hpar E0 hE0 z0 ha8 h2k hroom hE62 hcb hin63 hin hlo hhi hbase hinw
  · rw [← hCd]; simp only [List.all_append, stubJ_ok, startJ_ok, Bool.and_true, Bool.true_and]
    rw [← hDd]; exact defsJ_ok P ds 0 hs.length
  · have := At.len (at_ k hk) (defT_ne _ _ _ _)
    have : 0 < (defT (scAt P ds k) (dA ds k).body (P.T k) (dA ds k).nres).length := List.length_pos_iff.mpr (defT_ne _ _ _ _)
    omega

end Templates
