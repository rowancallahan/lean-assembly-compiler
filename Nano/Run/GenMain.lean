/- Opus box E: Gen + E's semantics + D's `main_bridge` composed (`gen_main`): on Gen success, a typed, linear program's
code runs main on safe J steps (`SStarX`) and returns `SemF κC p x`'s bytes, given that `semAt main` succeeds. -/
import Nano.Run.GenRunS
import Nano.SelfHost.Bridge.MainBridgeProg
import Nano.SelfHost.Bridge.MainOk
namespace Templates
open CallProbe C GenRef ParSpec

/-- the width chain has one def header per def -/
theorem wlen {X : Buf} {ds : List DefA} :
    ∀ {D i hs D'}, WDefs X D i hs D' X.length → ∀ (k : Nat) (r : List DefA), ds.drop k = r →
      SerAt X i (r.flatMap DefA.ser) → X.length = i + (r.flatMap DefA.ser).length → (∀ d ∈ r, DB d) →
      hs.length = r.length
  | _, _, _, _, .nil, k, r, _, _, hX, _ => by
    rcases r with _ | ⟨d, r⟩
    · rfl
    · exfalso; simp [DefA.ser] at hX
  | D, i, _, _, .cons (i1 := i1) t20 hW _ _ hr, k, r, hdr, sa, hX, hdb => by
    rcases r with _ | ⟨d, r⟩
    · exfalso; simp at hX
      have : tg X i = 0 := by simp [tg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X.length ≤ i)]
      rw [this] at t20; exact absurd t20 (by decide)
    obtain ⟨-, -, -, -, -, dnb⟩ := hdb d (by simp)
    simp only [List.flatMap_cons] at sa hX
    obtain ⟨saD, saR⟩ := sa.app
    simp only [DefA.ser] at saD
    obtain ⟨sa1, _⟩ := saD.app
    obtain ⟨_, sb⟩ := sa1.app
    have sbody : SerAt X (i + 6) d.body.ser := by simpa [Nat.add_assoc] using sb
    have e1 : i1 = i + 6 + d.body.ser.length := sk_det (w_sk hW) (ser_sk d.body (i + 6) dnb sbody)
    have := wlen hr (k + 1) r (drop_succ_of hdr)
      (by rw [e1]; simp only [DefA.ser, List.length_append, List.length_cons, List.length_nil] at saR
          rw [show i + 6 + d.body.ser.length + 1 = i + (0 + 1 + 1 + 1 + 1 + 1 + 1 + d.body.ser.length + (0 + 1)) by omega]
          exact saR)
      (by rw [hX, e1]; simp [DefA.ser]; omega) (fun d' h' => hdb d' (by simp [h']))
    simp [this]

theorem hs_len (c : List UInt8) (p : List DefA) (hXl : (serialize p).length < 2 ^ 31) (h : g41 c (serialize p) ≠ [])
    (hdb : ∀ d ∈ p, DB d) {hs T o} (hD : DefsC (serialize p) g_999 bnew 1 (g34 bnew g_999) hs T (serialize p).length o) :
    hs.length = p.length := by
  obtain ⟨-, hs', -, -, D, -, hW, -⟩ := gen41_full c (serialize p) hXl h
  obtain ⟨e, -⟩ := chains hD hW rfl (Nat.le_refl _)
  subst e
  exact wlen hW 0 p rfl (SerAt_serialize p) (by simp [serialize]; omega) hdb

/-- the scoping facts in E's per-def context -/
theorem par_sc {p : List DefA} (hP : NanoMain.GenP p) (P : PC) (k : Nat) (hk : k < p.length) :
    ScV (scAt P p k) (dA p k).body ∧ ∀ j, rd (dA p k).body j → j < (dA p k).npw := by
  have hd : p[k]? = some (dA p k) := by rw [NanoMain.dA_get p k hk]; exact List.getElem?_eq_getElem hk
  obtain ⟨a, b, -⟩ := NanoMain.genp_sc hP k (dA p k) hd (scAt P p k) rfl rfl rfl rfl (fun j hj dj hdj => by
    have hjl : j < p.length := by omega
    have : dA p j = dj := by
      rw [NanoMain.dA_get p j hjl]; rw [List.getElem?_eq_getElem hjl] at hdj; exact Option.some.inj hdj
    simp [scAt, scW, this])
  exact ⟨a, b⟩

/-- the end of a run from `s0` with the layout `KL` and main's stack from `E0` down: see `MainRuns` -/
def MainRun (KL : SimW.LayW) (E0 : Nat) (ov : Nat → Option HandRun) (C : List J) (pr : Nat) (T : Buf) (p : List DefA) (s0 : St) (x : List UInt8) : Prop :=
    (∀ vs H', semAt (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (NanoMain.inpW x) T ov) p (p.length - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = some (vs, H') →
    ∃ y, NanoMain.SemF NanoMain.κC p x = .ok y ∧
      (y.length ≤ (s0.x 14).toNat → (s0.x 13).toNat + y.length < 2 ^ 64 →
       ((s0.x 13).toNat + y.length ≤ (s0.x 12).toNat ∨ E0 ≤ (s0.x 13).toNat) →
       (∀ i, i < y.length → SimW.sok KL ((s0.x 13).toNat + i)) →
       ∃ s3, SimW.SStarX KL C (0, s0) (pr, s3) ∧ C[pr]? = some (.jalr 0 1) ∧ (∀ j, keepR j = true → s3.x j = s0.x j) ∧ s3.b = s0.b ∧ s3.x 1 = s0.x 1 ∧
         s3.x 8 = s0.x 8 ∧ s3.x 10 = (if y = [] then 1 else 0) ∧ s3.x 11 = UInt64.ofNat y.length ∧
         (∀ i, i < y.length → lbm s3.m ((s0.x 13).toNat + i) = (y.getD i 0).toUInt64)) ∧
      ((s0.x 14).toNat < y.length → StopAt KL C s0 (pr + 1))) ∧
    (∀ fk, fk ≠ .stuck → semAtF (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (NanoMain.inpW x) T ov) p (p.length - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = .error fk →
     StopAt KL C s0 (stubW fk))

/-- **the conclusion of `gen_main` / `gen_mainN` about a J program `C`** (Gen's, or Gen's with normal jal offsets):
from the start state `s0` with a layout `KL`, if `semAt main` succeeds then `SemF κC p x = .ok y` and `C` runs on safe
J steps to its return `pr` with `y` at a3, or, if `y` is longer than a4 says, to the stop behind it (`exitT (-34)` at `pr + 1`); if `semAtF main` fails with `fk`, `C` runs to the stub of `fk`.  `ov`: the defs whose code is written by hand -/
def MainRuns (ov : Nat → Option HandRun) (C : List J) (pr : Nat) (T : Buf) (p : List DefA) (s0 : St) (x : List UInt8) : Prop :=
  ∀ (KL : SimW.LayW) E0, ((s0.x 2 >>> 3) <<< 3).toNat = E0 + 8 → s0.x 0 = 0 → (s0.x 12).toNat % 8 = 0 →
    2048 ≤ (s0.x 12).toNat →
    (s0.x 12).toNat + 240 ≤ E0 → E0 < 2 ^ 62 → LinkOK C s0 →
    (s0.x 10).toNat + (s0.x 11).toNat < 2 ^ 63 →
    ((s0.x 10).toNat + (s0.x 11).toNat ≤ (s0.x 12).toNat ∨ E0 + 8 ≤ (s0.x 10).toNat) →
    KL.lo ≤ (s0.x 12).toNat → E0 + 8 ≤ KL.hi → s0.b = KL.base →
    (∀ i, i < (s0.x 11).toNat → SimW.bok KL ((s0.x 10).toNat + i)) → MainRun KL E0 ov C pr T p s0 x

/-- from the run of a program whose defs do what `semAt` says (`prog_runS`) to main's meaning -/
theorem mainRuns_of {ov : Nat → Option HandRun} {p : List DefA} {C : List J} {S : Nat} {T : Buf} {s0 : St} {x : List UInt8} {sigs : List NanoMain.Sig} {G : Nat → Prop} {Ks : List (List Nat)}
    (hTy : NanoMain.TyGProg p sigs G) (hO : OwnSpec.progOk [] [] Ks p = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2) (hv : NanoMain.OvR ov NanoMain.κC x sigs Ks p)
    (hx11 : s0.x 11 = UInt64.ofNat x.length) (hxl : x.length < 2 ^ 64)
    (hrun : ∀ (KL : SimW.LayW) E0, ((s0.x 2 >>> 3) <<< 3).toNat = E0 + 8 → s0.x 0 = 0 → (s0.x 12).toNat % 8 = 0 → 2048 ≤ (s0.x 12).toNat →
         (s0.x 12).toNat + 240 ≤ E0 → E0 < 2 ^ 62 → LinkOK C s0 →
         (s0.x 10).toNat + (s0.x 11).toNat < 2 ^ 63 →
         ((s0.x 10).toNat + (s0.x 11).toNat ≤ (s0.x 12).toNat ∨ E0 + 8 ≤ (s0.x 10).toNat) →
         KL.lo ≤ (s0.x 12).toNat → E0 + 8 ≤ KL.hi → s0.b = KL.base →
         (∀ i, i < (s0.x 11).toNat → SimW.bok KL ((s0.x 10).toNat + i)) →
         (∀ vs H', semAt (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (NanoMain.inpW x) T ov) p (p.length - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = some (vs, H') →
         ∀ (N : UInt64) (bs : Nat → UInt64), H'.m (vs.getD 0 0).toNat = some N →
         (s0.x 12).toNat + 16 ≤ (vs.getD 0 0).toNat → (vs.getD 0 0).toNat + 16 + 8 * N.toNat ≤ H'.top →
         (∀ i, i < N.toNat → H'.m ((vs.getD 0 0).toNat + 16 + 8 * i) = some (bs i)) →
         (N.toNat ≤ (s0.x 14).toNat → (s0.x 13).toNat + N.toNat < 2 ^ 64 →
         ((s0.x 13).toNat + N.toNat ≤ (s0.x 12).toNat ∨ E0 ≤ (s0.x 13).toNat) →
         (∀ i, i < N.toNat → SimW.sok KL ((s0.x 13).toNat + i)) →
         ∃ s3, SimW.SStarX KL C (0, s0) (S + 37, s3) ∧ C[S + 37]? = some (.jalr 0 1) ∧ (∀ j, keepR j = true → s3.x j = s0.x j) ∧ s3.b = s0.b ∧ s3.x 1 = s0.x 1 ∧
           s3.x 8 = s0.x 8 ∧ s3.x 10 = (if N = 0 then 1 else 0) ∧ s3.x 11 = N ∧
           (∀ i, i < N.toNat → lbm s3.m ((s0.x 13).toNat + i) = bs i &&& 255)) ∧
         ((s0.x 14).toNat < N.toNat → StopAt KL C s0 (S + 38))) ∧
         (∀ fk, fk ≠ .stuck → semAtF (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (NanoMain.inpW x) T ov) p (p.length - 1) [] E0 (startH ((s0.x 12).toNat + 16)) = .error fk →
         ∃ s2, SimW.SStarX KL C (0, s0) (stubW fk, s2) ∧ s2.m (s0.x 12).toNat = s0.x 1 ∧
           s2.m ((s0.x 12).toNat + 8) = s0.x 8 ∧ s2.x 0 = 0 ∧ (∀ j, keepR j = true → s2.x j = s0.x j) ∧ s2.b = s0.b)) :
    MainRuns ov C (S + 37) T p s0 x := by
  unfold MainRuns
  intro KL E0 hE0 z0 ha8 h2k hroom hE62 hcb hin63 hin hlo hhi hbase hinw
  have hR := hrun KL E0 hE0 z0 ha8 h2k hroom hE62 hcb hin63 hin hlo hhi hbase hinw
  refine ⟨fun vs H' hSd => ?_, hR.2⟩
  obtain ⟨a, l, rfl, hB, hS⟩ := NanoMain.main_bridge _ p sigs Ks x hTy hO hK2 hx11 rfl hxl NanoMain.ini_C hv E0 _ _ _
    (NanoMain.AHeap.start (hb := (s0.x 12).toNat + 16) (by omega) (by unfold nSizes; omega) (by omega)) hSd
  obtain ⟨_, -, b1, b2, b3, -, hll, h40, hm0, -, hcell⟩ := hB
  have hll' : l.length < 2 ^ 64 := by omega
  have hN := NanoMain.toNat_ofNat_lt hll'
  obtain ⟨hA, hL⟩ := hR.1 [a] H' hSd (UInt64.ofNat l.length) (fun i => l.getD i 0) hm0 b1 (by simp only [List.getD_cons_zero]; omega)
    (fun i hi => by rw [hN] at hi; simp only [List.getD_cons_zero]; rw [hcell i (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)])
  refine ⟨_, hS, fun hfit hQ hout hwO => ?_, fun hlong => hL (by rw [hN]; simpa using hlong)⟩
  simp only [List.length_map] at hfit hQ hout hwO ⊢
  obtain ⟨s3, h3, c31, kp, r1, r2, r3, r4, r5, r6⟩ := hA (by rw [hN]; exact hfit)
    (by rw [hN]; exact hQ) (by rw [hN]; exact hout) (fun i hi => by rw [hN] at hi; exact hwO i hi)
  refine ⟨s3, h3, c31, kp, r1, r2, r3, ?_, r5, fun i hi => ?_⟩
  · rw [r4]
    rcases l with _ | ⟨b, l⟩
    · rfl
    · have : UInt64.ofNat (b :: l).length ≠ 0 := fun e => by
        have := congrArg UInt64.toNat e; rw [hN] at this; simp at this
      rw [ite_eq_right this, ite_eq_right (by simp)]
  · rw [r6 i (by rw [hN]; exact hi)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]
    rw [← UInt64.toNat_inj]
    simp [UInt64.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 8]

/-- **Gen's code runs main as `SemF`**: on g41 success for a program `p` with `GenP` with an ownership witness (kinds ≤ 2), and
input bytes `x` at a0 (a1 = |x|): if `semAt main` succeeds in the work area, then `SemF κC p x = .ok y` and C's code
(safe J steps, which every target simulates) returns to ra with a1 = |y| and `y` at a3. -/
theorem gen_main (c : List UInt8) {p : List DefA} (hP : NanoMain.GenP p)
    (Ks : List (List Nat)) (hO : OwnSpec.progOk [] [] Ks p = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hXl : (serialize p).length < 2 ^ 31) (h : g41 c (serialize p) ≠ []) (hdb : ∀ d ∈ p, DB d)
    (s0 : St) (x : List UInt8) (hx11 : s0.x 11 = UInt64.ofNat x.length) (hxl : x.length < 2 ^ 64)
    (hxm : ∀ i, i < x.length → lbm s0.m ((s0.x 10).toNat + i) = (x.getD i 0).toUInt64) :
    ∃ (C : List J) (pr S : Nat) (T : Buf),
      g41 c (serialize p) = g40 16777216 c (C.map encG) 0 [] ∧ C.length < 2 ^ 18 ∧ At C 0 (stubJ S) ∧
      (∃ w, At C S (startJ S w)) ∧ S + 43 ≤ C.length ∧ GL C ∧ At C (pr + 1) (exitT (-34)) ∧
      MainRuns (fun _ => none) C pr T p s0 x := by
  have hx11' : (s0.x 11).toNat = x.length := by rw [hx11]; exact NanoMain.toNat_ofNat_lt hxl
  obtain ⟨hs, T, o, hD, hne, hg, hc18, hst, hss, h32, hwd, hrun⟩ := gen_runS c p hXl h hdb s0 (NanoMain.inpW x)
    (fun i hi => by rw [hx11'] at hi; exact hxm i hi)
  have hsl := hs_len c p hXl h hdb hD
  refine ⟨_, stubN + (defsJ (pcOf 268435456 ((s0.x 12).toNat + 16) (s0.x 11) (NanoMain.inpW x) T) p 0 hs.length).length + 37, _, T, hg, hc18, hst, ⟨_, hss⟩, h32,
    hwd (fun k hk => (par_sc hP _ k (by omega)).1), At.dt hss 38 5 (by rw [startJ_len]; omega), ?_⟩
  rw [hsl] at hrun ⊢
  obtain ⟨sigs, _, hTy⟩ := hP.ty
  exact mainRuns_of hTy hO hK2 NanoMain.OvP.none hx11 hxl fun KL => hrun KL fun k hk => par_sc hP _ k hk

end Templates
