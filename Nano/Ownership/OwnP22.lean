/- Nano/Ownership/OwnP22: the root LOOP frame (tag 10): each arm starts from fresh flags; after the zero arm its
entries are transferred; after the step arm its entries are transferred and joined with the zero arm's. -/
import Nano.Ownership.OwnP21
namespace OwnP
open C OwnSpec ParSpec

theorem ph2_loop {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 2) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 10) (hc : r.c < r.n) :
    Reach W (s, f, v) (fun σ => St W σ.1 σ.2.1 σ.2.2
      { A with F := List.replicate W.ns false, Φ := Φ0 ++ [r.set 5 A.es.length], ph := 0 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, f1, f2, -, -, -, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph2 hS hp]
  unfold o33; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r6 := (regs hS).2.2.2.2.2.1
  simp only [lit] at r7 r6 ⊢
  have g1 := hsm 1 (by omega); have g2 := hsm 2 (by omega)
  simp only [Fr.fld] at g1 g2
  simp only [f0, f1, f2, r7, r6, u_lt' (show r.c < 2 ^ 64 by omega) (show r.n < 2 ^ 64 by omega), hc, if_true, hg,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 10) = true from rfl, Bool.false_eq_true, if_false]
  have hS1 := rs_set hS (A' := { A with F := List.replicate W.ns false, ph := 0 }) (r := 11) (by omega) (u 0)
    (by simp [regL]) rfl
  have hS2 := o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 5) (by omega) A.es.length
  left
  exact ⟨hS2, (by rw [← hN]; exact rf_zero hF hB), hV, hT, bnd_frame (A := { A with F := List.replicate W.ns false }) hB hΦ
    (small_set hsm (by omega) (by omega)) (by omega)⟩

/-- after the zero arm: transfer, a := entries end, done := 1 -/
theorem ph1_loop_z {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 10) (hc : r.c = 0) {pre ez : List Nat} (hes : A.es = pre ++ ez)
    (hpre : pre.length = r.vc) :
    Reach W (s, f, v) (fun σ => ∃ Fz kz, tr A.F ez = some (Fz, kz) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := Fz, es := pre ++ kz, Φ := Φ0 ++ [Fr.set (Fr.set r 6 A.es.length) 2 1], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, f2, -, -, f5, -, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + ez.length := by rw [hes]; simp
  have hesb := hB.2.2.2.2.2.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r8 := (regs hS).2.2.2.2.2.2.2.1
  simp only [lit] at r7 r8 ⊢
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, if_false, f0, f2, f5, r7, r8, hg, hc,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 5) = false from rfl, show (u 10 == u 10) = true from rfl,
    if_true, show (u 0 == u 0) = true from rfl]
  rcases o15_ok N A f v r.vc hS hF hV hB (by omega) with ⟨Fz, kz, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only
    have hdrop : A.es.drop r.vc = ez := by rw [hes, ← hpre]; simp
    have htake : A.es.take r.vc = pre := by rw [hes, ← hpre]; simp
    rw [hdrop] at htr; rw [htake] at hV1
    obtain ⟨hkl, hkv⟩ := tr_len' _ _ _ _ htr
    left; refine ⟨Fz, kz, htr, ?_⟩
    have hb30 := hB.2.2.2.2.2.1
    have hS0 : RS W s { A with F := Fz, es := pre ++ kz } := rs_congr hS rfl rfl (by simp [hesl, hkl]) rfl rfl
    have hS1 : RS W (bset s (u 11) (u 2)) { A with F := Fz, es := pre ++ kz, ph := 2 } :=
      rs_set hS0 (r := 11) (by omega) _ (by simp [regL]) rfl
    have hS2 := o2_eq hS1 (Φ0 := Φ0) (r := r) hΦ hb30 (k := 6) (by omega) A.es.length
    have hS3 := o2_eq hS2 (Φ0 := Φ0) (r := r.set 6 A.es.length) rfl (by simpa [hΦ] using hb30) (k := 2) (by omega) 1
    have hsm6 := small_set hsm (k := 6) (by omega) (show A.es.length < 2 ^ 60 by omega)
    have hsm2 := small_set hsm6 (k := 2) (by omega) (show 1 < 2 ^ 60 by omega)
    refine ⟨hS3, hF1, hV1, hT, ?_⟩
    refine bnd_gen hB rfl ?_ hB.2.2.2.2.2.2.1 ?_ ?_ ?_ (show 2 < 3 by omega)
    · have := hB.2.2.2.2.2.1; rw [hΦ] at this; simp at this; simp; omega
    · simp; omega
    · intro e he; simp at he; rcases he with he | he
      · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
      · have := hkv e he; omega
    · intro x hx; rcases List.mem_append.mp hx with h | h
      · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
      · simp at h; subst h; exact hsm2
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    exact o2_err (o2_err (err_bset (by decide) herr) (by omega) (by omega) _) (by omega) (by omega) _

theorem len2 {s : Buf} (h : bget s 1 = 1) : 2 ≤ s.length := by
  simp only [bget] at h; rw [show (1 : UInt64).toNat = 1 from rfl] at h
  rcases Nat.lt_or_ge s.length 2 with hc | hc
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; exact absurd h (by decide)
  · exact hc

/-- `o44` = 1: the entries agree -/
theorem o44_eq : ∀ (n : Nat) (v : Buf) (a m j w : Nat), a + w < 2 ^ 64 → m + w < 2 ^ 64 → j ≤ w → w - j ≤ n →
    o44 n v (u a) (u m) (u j) (u w) = u 1 → ∀ i, j ≤ i → i < w → v.getD (a + i) 0 = v.getD (m + i) 0
  | 0, v, a, m, j, w, _, _, hj, hn, _, i, hi, hiw => by omega
  | n + 1, v, a, m, j, w, ha, hm, hj, hn, h, i, hi, hiw => by
    rw [o44] at h
    simp only [lit] at h
    rw [if_pos ((u_lt (by omega) (by omega)).mpr (by omega))] at h
    rw [show u a + u j = u (a + j) from u_add a j, show u m + u j = u (m + j) from u_add m j,
      bget_u v (by omega), bget_u v (by omega)] at h
    by_cases hv : v.getD (a + j) 0 = v.getD (m + j) 0
    · rw [if_pos (by simpa using hv)] at h
      rw [show u j + u 1 = u (j + 1) from u_add j 1] at h
      by_cases hij : i = j
      · subst hij; exact hv
      · exact o44_eq n v a m (j + 1) w ha hm (by omega) (by omega) h i (by omega) hiw
    · rw [if_neg (by simpa using hv)] at h; exact absurd h (by decide)

theorem ks_eq_kz {kz ks pre : List Nat} (hlen : kz.length = ks.length) (hb : ∀ e ∈ pre ++ kz ++ ks, e < 2 ^ 30) (v : Buf)
    (hv : ∀ q < (pre ++ kz ++ ks).length, v.getD q 0 = u ((pre ++ kz ++ ks).getD q 0))
    (h : ∀ i, 0 ≤ i → i < kz.length → v.getD (pre.length + i) 0 = v.getD (pre.length + kz.length + i) 0) : ks = kz := by
  apply List.ext_getElem hlen.symm
  intro i h1 h2
  have e1 := hv (pre.length + i) (by simp; omega)
  have e2 := hv (pre.length + kz.length + i) (by simp; omega)
  rw [h i (Nat.zero_le _) h2, e2, getD_app3] at e1
  rw [getD_app3] at e1
  simp only [show ¬ (pre.length + kz.length + i < pre.length) by omega,
    show ¬ (pre.length + kz.length + i < pre.length + kz.length) by omega, if_false,
    show ¬ (pre.length + i < pre.length) by omega, show pre.length + i < pre.length + kz.length by omega, if_true,
    show pre.length + kz.length + i - pre.length - kz.length = i by omega, show pre.length + i - pre.length = i by omega] at e1
  have hk : kz.getD i 0 < 2 ^ 30 := by
    apply hb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; simp
  have hk2 : ks.getD i 0 < 2 ^ 30 := by
    apply hb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; simp
  have := (u_inj (by omega) (by omega)).mp e1.symm
  have hkz' : kz.getD i 0 = kz[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hks' : ks.getD i 0 = ks[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [← hkz', ← hks']; exact this.symm

/-- after the step arm: transfer; its kinds are empty or the zero arm's `kz` (`OwnSpec.defOk`); the value top = the zero arm's -/
theorem ph1_loop_s {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hp : A.ph = 1) {Φ0 : List Fr} {r : Fr}
    (hΦ : A.Φ = Φ0 ++ [r]) (hg : r.g = 10) (hc : r.c = 1) {pre kz es : List Nat} (hes : A.es = pre ++ kz ++ es)
    (hvb : pre.length = r.vb) (ha : pre.length + kz.length = r.a) (hvc : pre.length + kz.length = r.vc) :
    Reach W (s, f, v) (fun σ => ∃ Fs ks, tr A.F es = some (Fs, ks) ∧ (ks = [] ∨ ks = kz) ∧
      St W σ.1 σ.2.1 σ.2.2 { A with F := Fs, es := pre ++ kz, Φ := Φ0 ++ [Fr.set r 2 2], ph := 2 }) := by
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSt
  obtain ⟨f0, -, f2, -, f4, f5, f6, -, hsm⟩ := frame_facts hS hB hΦ
  have hesl : A.es.length = pre.length + kz.length + es.length := by rw [hes]; simp; omega
  have hesb := hB.2.2.2.2.2.2.2.1
  apply reach_one hS
  rw [stp_eq, o30_ph1 hS hp]
  unfold o32; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r7 := (regs hS).2.2.2.2.2.2.1
  have r8 := (regs hS).2.2.2.2.2.2.2.1
  simp only [lit] at r7 r8 ⊢
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, if_false, f0, f2, f5, r7, hg, hc,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 5) = false from rfl, show (u 10 == u 10) = true from rfl,
    if_true, show (u 1 == u 0) = false from rfl]
  rcases o15_ok N A f v r.vc hS hF hV hB (by omega) with ⟨Fs, ks, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only [f4, f6, r8, show (u 0 == u 0) = true from rfl, if_true]
    have hdrop : A.es.drop r.vc = es := by rw [hes, ← hvc, ← List.length_append, List.drop_left]
    have htake : A.es.take r.vc = pre ++ kz := by rw [hes, ← hvc, ← List.length_append, List.take_left]
    rw [hdrop] at htr; rw [htake] at hV1
    obtain ⟨hkl, hkv⟩ := tr_len' _ _ _ _ htr
    have hS0 : RS W s { A with F := Fs, es := pre ++ kz ++ ks } := rs_congr hS rfl rfl (by simp [hesl, hkl]; omega) rfl rfl
    have hB1 : Bnd W { A with F := Fs, es := pre ++ kz ++ ks } := by
      refine bnd_gen hB rfl hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.1 ?_ ?_ hB.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2
      · simp; omega
      · intro e he; simp at he; rcases he with he | he | he
        · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
        · exact hB.2.2.2.2.2.2.2.2.1 e (by rw [hes]; simp [he])
        · have := hkv e he; omega
    have hV1' : RV v' { A with F := Fs, es := pre ++ kz ++ ks } := hV1
    have hlen : A.es.length = pre.length + kz.length + ks.length := by rw [hesl, hkl]
    simp only [← ha, ← hvb, hlen]
    have hbnd : pre.length + kz.length + ks.length < 2 ^ 64 := by omega
    -- the end state
    have hS2 : RS W (bset s (u 7) (u (pre.length + kz.length))) { A with F := Fs, es := pre ++ kz } := by
      have := rs_es hS0 (pre ++ kz) (by simp; omega); simpa using this
    have hV2 : RV v' { A with F := Fs, es := pre ++ kz } := rv_prefix hV1' (pre := pre ++ kz) (acc := ks) (by simp)
    have hB2 : Bnd W { A with F := Fs, es := pre ++ kz } := bnd_prefix hB1 (pre := pre ++ kz) (acc := ks) (by simp)
    have hend : St W (o2 (bset (bset s (u 7) (u (pre.length + kz.length))) (u 11) (u 2)) (u 2) (u 2)) f' v'
        { A with F := Fs, es := pre ++ kz, Φ := Φ0 ++ [Fr.set r 2 2], ph := 2 } := by
      have hS3 := rs_set hS2 (A' := { A with F := Fs, es := pre ++ kz, ph := 2 }) (r := 11) (by omega) (u 2)
        (by simp [regL]) rfl
      have hS4 := o2_eq hS3 (Φ0 := Φ0) (r := r) hΦ hB.2.2.2.2.2.1 (k := 2) (by omega) 2
      have hsm2 := small_set hsm (k := 2) (by omega) (show 2 < 2 ^ 60 by omega)
      refine ⟨hS4, hF1, hV2, hT, ?_⟩
      refine bnd_gen hB2 rfl ?_ hB2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2.1 hB2.2.2.2.2.2.2.2.2.1 ?_ (show 2 < 3 by omega)
      · have := hB.2.2.2.2.2.1; rw [hΦ] at this; simp at this; simp; omega
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hB.2.2.2.2.2.2.2.2.2.1 x (by rw [hΦ]; simp [h])
        · simp at h; subst h; exact hsm2
    have herr1 : ∀ z : Buf, bget z 1 = 1 → ∀ i x, bget (o2 (bset (bset z (u 7) (u i)) (u 11) (u 2)) (u 2) (u x)) 1 = 1 := by
      intro z hz i x
      exact o2_err (err_bset (by decide) (err_bset (by decide) hz)) (by omega) (by omega) _
    have hl2 : 2 ≤ s.length := by have := hS.1; omega
    by_cases hk0 : ks.length = 0
    · have hks : ks = [] := List.eq_nil_of_length_eq_zero hk0
      have hbm : (u (pre.length + kz.length + ks.length) == u (pre.length + kz.length)) = true := by
        rw [u_beq hbnd (by omega)]; simp [hk0]
      simp only [hbm, if_true]
      left; exact ⟨Fs, ks, htr, .inl hks, hend⟩
    · have hbm : (u (pre.length + kz.length + ks.length) == u (pre.length + kz.length)) = false := by
        rw [u_beq hbnd (by omega)]; exact decide_eq_false (by omega)
      simp only [hbm, Bool.false_eq_true, if_false]
      have e1 : u (pre.length + kz.length) - u pre.length = u kz.length := by
        rw [u_sub (by omega) (by omega)]; congr 1; omega
      have e2 : u (pre.length + kz.length + ks.length) - u (pre.length + kz.length) = u ks.length := by
        rw [u_sub (by omega) (by omega)]; congr 1; omega
      rw [e1, e2, u_beq (by omega) (by omega)]
      by_cases hkk : kz.length = ks.length
      · rw [if_pos (decide_eq_true hkk)]
        by_cases ho : o44 N v' (u pre.length) (u (pre.length + kz.length)) (u 0) (u kz.length) = u 1
        · have : (o44 N v' (u pre.length) (u (pre.length + kz.length)) (u 0) (u kz.length) == u 1) = true := by simp [ho]
          simp only [this, if_true]
          left
          refine ⟨Fs, ks, htr, .inr (ks_eq_kz (pre := pre) (by omega) ?_ v' ?_ ?_), hend⟩
          · intro e he; exact hB1.2.2.2.2.2.2.2.2.1 e he
          · intro q hq; exact hV1'.2.2 q hq
          · intro i _ hi
            exact o44_eq N v' pre.length (pre.length + kz.length) 0 kz.length (by omega) (by omega) (by omega) (by omega)
              ho i (by omega) (by omega)
        · have : (o44 N v' (u pre.length) (u (pre.length + kz.length)) (u 0) (u kz.length) == u 1) = false := by rw [beq_eq_false_iff_ne]; exact ho
          simp only [this, Bool.false_eq_true, if_false]
          right; exact herr1 _ (err_set1 (by omega)) _ _
      · rw [if_neg (fun h => hkk (of_decide_eq_true h))]
        right; exact herr1 _ (err_set1 (by omega)) _ _
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    have hl := len2 herr
    repeat' split
    all_goals first
      | exact o2_err (err_bset (by decide) (o28_err herr)) (by omega) (by omega) _
      | exact o2_err (err_bset (by decide) (err_bset (by decide) herr)) (by omega) (by omega) _
      | exact o2_err (err_bset (by decide) (err_bset (by decide) (err_set1 (by omega)))) (by omega) (by omega) _
      | exact o2_err (err_bset (by decide) (err_set1 (by omega))) (by omega) (by omega) _

end OwnP
