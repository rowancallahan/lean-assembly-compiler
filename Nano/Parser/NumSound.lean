/- Nano/Parser/NumSound: **the numeral check is sound**: `C.u10` (Nano/Parser/NumC.lean) accepts a serialized program
only if `NumSpec.numOkP` holds, and then returns its input. -/
import Nano.Parser.NumPNil
namespace NumP
open C ParSpec OwnP
open Templates (NB NBL)

/-- the def table: kind and result width per def -/
def tbl (q : List DefA) : Buf := q.flatMap fun df => [u df.kind, u df.nres]

theorem tbl_len (q : List DefA) : (tbl q).length = 2 * q.length := by
  induction q with
  | nil => rfl
  | cons df q ih => simp [tbl] at ih ⊢; omega

theorem tbl_get : ∀ (q : List DefA) (i : Nat), i < q.length →
    (tbl q).getD (2 * i) 0 = u ((q.map (·.kind)).getD i 0) ∧ (tbl q).getD (2 * i + 1) 0 = u ((q.map (·.nres)).getD i 1)
  | [], _, h => by simp at h
  | df :: q, 0, _ => by simp [tbl]
  | df :: q, i + 1, h => by
    have := tbl_get q i (by simp at h; omega)
    simp only [tbl, List.flatMap_cons] at this ⊢
    refine ⟨?_, ?_⟩
    · rw [show 2 * (i + 1) = [u df.kind, u df.nres].length + 2 * i by simp; omega, BufL.getD_app_right, this.1]; simp
    · rw [show 2 * (i + 1) + 1 = [u df.kind, u df.nres].length + (2 * i + 1) by simp; omega, BufL.getD_app_right, this.2]
      simp

theorem ser_def_len (df : DefA) : df.ser.length = df.body.ser.length + 7 := by simp [DefA.ser]

theorem drop_defs {x : Buf} {i : Nat} {df : DefA} {q : List DefA} (hx : x.drop i = (df :: q).flatMap DefA.ser) :
    x.drop i = df.ser ++ q.flatMap DefA.ser ∧ x.drop (i + df.ser.length) = q.flatMap DefA.ser := by
  have h1 : x.drop i = df.ser ++ q.flatMap DefA.ser := by rw [hx]; simp
  exact ⟨h1, by rw [← List.drop_drop, h1]; simp⟩

/-- `u60`: the def table -/
theorem u60_ok {x : Buf} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (q : List DefA) (D : Buf) (i : Nat),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → 0 < i → i ≤ x.length →
    (u60 n x D (u i)).2 = 1 → (u60 n x D (u i)).1 = D ++ tbl q
  | 0, _, _, _, _, _, _, _, h => by simp [u60] at h
  | n + 1, [], D, i, hx, _, _, hil, _ => by
    have hi : x.length ≤ i := by
      have := congrArg List.length hx; simp at this; omega
    rw [u60, ite_eq_right (by rw [bsize_u, u_lt' (by omega) (by omega)]; omega)]; simp [tbl]
  | n + 1, df :: q, D, i, hx, hdb, hi, hil, h => by
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    have hcl := drop_len hx1 (by simp [DefA.ser])
    obtain ⟨-, -, -, hk, hr, hnb⟩ := hdb df (by simp)
    have hlt : u i < bsize x := by rw [bsize_u, u_lt' (by omega) (by omega)]; simp [DefA.ser] at hcl; omega
    have r0 : bget x (u i) = 20 := by
      rw [show u i = u (i + 0) from rfl, rd hx1 (k := 0) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]
    have r4 : bget x (u i + 4) = u df.kind := by
      rw [show (4 : UInt64) = u 4 from rfl, u_add, rd hx1 (k := 4) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser, toU]
    have r5 : bget x (u i + 5) = u df.nres := by
      rw [show (5 : UInt64) = u 5 from rfl, u_add, rd hx1 (k := 5) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser, toU]
    have hx6 : x.drop (i + 6) = df.body.ser ++ ([21] ++ q.flatMap DefA.ser) := by
      have h0 : x.drop i = [20, u df.id, u df.npw, u df.nslots, u df.kind, u df.nres] ++
          (df.body.ser ++ ([21] ++ q.flatMap DefA.ser)) := by rw [hx1]; simp [DefA.ser, toU]
      simpa using drop_shift h0
    have e6 : u i + 6 = u (i + 6) := by rw [show (6 : UInt64) = u 6 from rfl, u_add]
    rw [u60] at h ⊢
    zeta_at at h ⊢
    rw [ite_eq_left hlt, r0, ite_eq_left (keq (show ((20 : UInt64) == 20) = true from rfl)), e6] at h ⊢
    rcases u15_ok (by omega) hx6 hnb with h15 | ⟨h15, -⟩
    · rw [h15, ite_eq_left (keq (show ((0 : UInt64) == 0) = true from rfl))] at h
      exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    have hne : (u (i + 6 + df.body.ser.length) == 0) = false := by
      rw [u0, u_beq (by simp [DefA.ser] at hcl; omega) (by omega)]; exact decide_eq_false (by omega)
    have r21 : bget x (u (i + 6 + df.body.ser.length)) = 21 := by
      have := drop_shift hx6
      rw [show i + 6 + df.body.ser.length = i + 6 + df.body.ser.length + 0 from rfl,
        rd this (k := 0) (by simp) (by simp [DefA.ser] at hcl; omega)]; rfl
    rw [h15, ite_eq_right (kne hne), r21, ite_eq_left (keq (show ((21 : UInt64) == 21) = true from rfl)), r4, r5] at h ⊢
    have e1 : u (i + 6 + df.body.ser.length) + 1 = u (i + df.ser.length) := by rw [u1, u_add, ser_def_len]; congr 1; omega
    rw [e1] at h ⊢
    rw [u60_ok hxl n q _ _ hx2 (fun d hd => hdb d (by simp [hd])) (by omega) hcl h]
    simp [tbl, bpush]

/-- the table is the program's kinds and widths -/
theorem lk_tbl {x : Buf} (hxl : x.length < 2 ^ 23) (p : List DefA) (hp : p.length < 2 ^ 23)
    (hdb : ∀ df ∈ p, Templates.DB df) : LK x (tbl p) (p.map (·.kind)) (p.map (·.nres)) := by
  refine ⟨⟨hxl, by rw [tbl_len]; simp, by simp; omega, fun i hi => ?_, fun i hi => ?_⟩, by simp, fun i hi => ?_, fun i hi => ?_⟩
  · simp at hi; exact (tbl_get p i hi).2
  · simp at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simpa using (hdb p[i] (List.getElem_mem hi)).2.2.2.2.1
  · simp at hi; exact (tbl_get p i hi).1
  · simp at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simpa using (hdb p[i] (List.getElem_mem hi)).2.2.2.1

/-- `u61`: every def passes -/
theorem u61_ok {x d : Buf} {ks ws : List Nat} (hK : LK x d ks ws) : ∀ (n : Nat) (q : List DefA) (i : Nat)
    (b t g s y y1 y2 : Buf) (A : List NumSpec.G),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → 0 < i → BI b t g s y y1 y2 → g = encG A →
    u61 n x d (u i) b t g s y y1 y2 = 1 → ∀ df ∈ q, NumSpec.numOkD ks ws df = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [u61] at h
  | n + 1, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, df :: q, i, b, t, g, s, y, y1, y2, A, hx, hdb, hi, hB, hgA, h => by
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    have hxl := hK.lc.xl
    have hcl := drop_len hx1 (by simp [DefA.ser])
    have hlt : u i < bsize x := by rw [bsize_u, u_lt' (by omega) (by omega)]; simp [DefA.ser] at hcl; omega
    rw [u61, ite_eq_left hlt] at h
    obtain ⟨-, hnpw, hns, -, -, hnbd⟩ := hdb df (by simp)
    have hx3 : bget x (u i + 3) = u df.nslots := by
      rw [u3, u_add, rd hx1 (k := 3) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser, toU]
    have hx2' : bget x (u i + 2) = u df.npw := by
      rw [show (2 : UInt64) = u 2 from rfl, u_add, rd hx1 (k := 2) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser, toU]
    have hx6 : x.drop (i + 6) = df.body.ser ++ ([21] ++ q.flatMap DefA.ser) := by
      have h0 : x.drop i = [20, u df.id, u df.npw, u df.nslots, u df.kind, u df.nres] ++
          (df.body.ser ++ ([21] ++ q.flatMap DefA.ser)) := by rw [hx1]; simp [DefA.ser, toU]
      simpa using drop_shift h0
    have e6 : u i + 6 = u (i + 6) := by rw [show (6 : UInt64) = u 6 from rfl, u_add]
    generalize hR : u80 x d (u i) b t g s y y1 y2 = R at h
    obtain ⟨k, i1, b1', t1', g1', s1', y3', y4', y5'⟩ := R
    iota_only at h
    by_cases hk : k = 1
    rotate_left
    · rw [ite_eq_right (by simpa using hk)] at h; exact absurd h (by decide)
    subst hk
    rw [ite_eq_left (keq rfl)] at h
    unfold u80 at hR
    generalize h79 : u79 x y1 y2 (u i) = R at hR
    obtain ⟨f1, w1, ka⟩ := R
    iota_only at hR
    by_cases hka : ka = 1
    rotate_left
    · rw [ite_eq_right (by simpa using hka)] at hR; simp only [Prod.mk.injEq] at hR; exact absurd hR.1 (by decide)
    subst hka
    rw [ite_eq_left (keq rfl)] at hR
    have hbody : df.body.ser.length ≤ 2 ^ 24 := by simp [DefA.ser] at hcl; omega
    have h79' := u79_ok (np := df.npw) hxl hx3 (by omega) hx6 hnbd hbody (by omega) hB.sc.2.1 hB.sc.2.2
    rw [h79] at h79'
    obtain ⟨hL, hm1, hf1⟩ := h79' rfl
    have hB' : BI b t g s y w1 f1 := ⟨hB.lb, hB.lt, hB.lg, hB.ls, ⟨hB.sc.1, hm1, hf1⟩⟩
    have hd := def_ok hK (hdb df (by simp)) hx1 hi hB' hgA
    rw [hx3, e6] at hd hR
    rw [hx2'] at hR
    generalize u48 x d (u (i + 6)) (u df.nslots) b t g s y w1 f1 = W at hR hd
    obtain ⟨e, g1, b1, t1, s1, y5, ok, f2, h2⟩ := W
    iota_only at hR
    simp only [Prod.mk.injEq] at hR
    obtain ⟨hk', ei, eb1, et1, eg1, es1, ey3, ey4, ey5⟩ := hR
    subst ei eb1 et1 eg1 es1 ey3 ey4 ey5
    by_cases hok : ok = 1
    · subst hok
      obtain ⟨he, hnum, X, hXp, hg1, hB1, hmk⟩ := hd rfl
      simp only at he hg1 hB1 hmk
      subst he
      rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))] at hk'
      by_cases h21 : (bget x (u (i + 6 + df.body.ser.length)) == 21) = true
      · have e1 : u (i + 6 + df.body.ser.length) + 1 = u (i + df.ser.length) := by
          rw [u1, u_add, ser_def_len]; congr 1; omega
        rw [e1] at h
        rw [ite_eq_left h21] at hk'
        by_cases h96 : (u96 16777216 x (u (i + 6)) 1 == 1) = true
        rotate_left
        · rw [ite_eq_right h96] at hk'; exact absurd hk' (by decide)
        rw [ite_eq_left h96] at hk'
        have hnil : NumSpec.nilOk (2 ^ 24) df.body = true :=
          u96_body (np := df.npw) hxl hx6 hnbd hbody (by omega) (by simpa using h96)
        have hev : ((NumSpec.col (2 ^ 24) ks ws [] 1 df.body).1.all (fun g => g.vs.isEmpty || !(g.d == 1 || g.vs.any
              (NumSpec.marked 1 (NumSpec.col (2 ^ 24) ks ws [] 1 df.body).1 (df.nslots + 1) []).contains)) ||
            !NumSpec.evt df.npw (2 ^ 24) df.body) = true := by
          by_cases h90 : (u90 16777216 f2 g1 (bsize g) == 1) = true
          · have hgl : g1.length < 2 ^ 62 := by have := hB1.lg; omega
            have hv := u90_ok f2 hgl 16777216 A X hg1 (by rw [hgA, bsize_u] at h90; simpa using h90)
            rw [Bool.or_eq_true]; left
            rw [List.all_eq_true]
            intro G hG
            have hGX := hXp.mem_iff.2 hG
            rcases hv G hGX with h | h
            · rw [h]; rfl
            · rw [hmk G hGX] at h
              rw [h]; simp
          · rw [ite_eq_right h90] at hk'
            by_cases h92 : (u92 x (u (i + 6)) (u df.npw) == 0) = true
            · have := u92_ok (np := df.npw) hnpw hxl hx6 hnbd hbody (by omega) (by simpa using h92)
              rw [this]; simp
            · rw [ite_eq_right h92] at hk'; exact absurd hk' (by decide)
        have ih := u61_ok hK n q _ b1 t1 g1 s1 f2 h2 y5 (A ++ X) hx2 (fun d hd => hdb d (by simp [hd])) (by omega) hB1 hg1 h
        intro df' hdf'
        simp at hdf'; rcases hdf' with rfl | hdf'
        · rw [numOkD_eq]; rw [numC] at hnum
          simp only [Bool.and_eq_true] at hnum ⊢
          exact ⟨⟨⟨⟨hnum.1, hL⟩, hev⟩, hnil⟩, hnum.2⟩
        · exact ih df' hdf'
      · rw [ite_eq_right h21] at hk'; exact absurd hk' (by decide)
    · rw [ite_eq_right (by simpa using hok)] at hk'; exact absurd hk' (by decide)

theorem len_le_ser : ∀ p : List DefA, p.length ≤ (p.flatMap DefA.ser).length
  | [] => by simp
  | df :: p => by have := len_le_ser p; simp [DefA.ser] at this ⊢; omega

theorem u11_ok (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hlen : (serialize p).length < 2 ^ 64) :
    u11 (serialize p) = 1 → NumSpec.numOkP p = true := by
  unfold u11
  rw [ite_eq_left (by show (bget (2 :: p.flatMap DefA.ser) 0 == 2) = true; rfl)]
  by_cases hs : bsize (serialize p) < 8388608
  rotate_left
  · rw [ite_eq_right hs]; intro h; exact absurd h (by decide)
  rw [ite_eq_left hs]
  have hxl : (serialize p).length < 2 ^ 23 := by
    rw [bsize_u, show (8388608 : UInt64) = u (2 ^ 23) from rfl, u_lt' hlen (by omega)] at hs; exact hs
  have hx1 : (serialize p).drop 1 = p.flatMap DefA.ser := by simp [serialize]
  have h60 := u60_ok hxl 16777216 p bnew 1 hx1 hdb (by omega) (by simp [serialize])
  rw [u1e] at h60
  generalize u60 16777216 (serialize p) bnew 1 = V at h60 ⊢
  obtain ⟨d, ok⟩ := V
  iota_only
  by_cases hok : ok = 1
  rotate_left
  · rw [ite_eq_right (by simpa using hok)]; intro h; exact absurd h (by decide)
  subst hok
  rw [ite_eq_left (keq (show ((1 : UInt64) == 1) = true from rfl))]
  have hd := h60 rfl; simp [bnew] at hd
  subst hd
  intro h
  have hpl : p.length < 2 ^ 23 := by
    have := len_le_ser p
    have e : (serialize p).length = (p.flatMap DefA.ser).length + 1 := rfl
    omega
  have hK := lk_tbl hxl p hpl hdb
  have := u61_ok hK 16777216 p 1 bnew bnew bnew bnew bnew bnew bnew [] hx1 hdb (by omega)
    ⟨by simp [bnew], by simp [bnew], by simp [bnew], by simp [bnew], by simp [bnew], by simp [bnew], by simp [bnew]⟩
    (by simp [encG, bnew]) (by rw [u1e]; exact h)
  unfold NumSpec.numOkP
  simp only [List.all_eq_true]
  exact this

/-- **the numeral check is sound**: if `C.u10` accepts the serialized program, every def's numerals mean what Lean's
mean (`NumSpec.numOkP`), and `C.u10` returns its input unchanged -/
theorem u10_sound (p : List ParSpec.DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hlen : (ParSpec.serialize p).length < 2 ^ 64)
    (h : C.u10 (ParSpec.serialize p) ≠ []) :
    NumSpec.numOkP p = true ∧ C.u10 (ParSpec.serialize p) = ParSpec.serialize p := by
  unfold C.u10 at h ⊢
  by_cases h11 : (u11 (serialize p) == 1) = true
  · rw [ite_eq_left h11]
    exact ⟨u11_ok p hdb hlen (by simpa using h11), rfl⟩
  · rw [ite_eq_right h11] at h; exact absurd rfl h

end NumP
