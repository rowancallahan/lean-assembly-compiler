/- Nano/Ownership/OwnPRoot: the def body at the root: the root LOOP frame, the walk loop `o34`, one verify walk = `defOk`'s body result.
(parts [OwnP22] … [OwnP26]; each part has its own header comment, marked [OwnPn].) -/
import Nano.Ownership.OwnPNode
import Nano.Ownership.OwnPBase
import Nano.Ownership.OwnSpec

/- [OwnP22] the root LOOP frame (tag 10): each arm starts from fresh flags; after the zero arm its
entries are transferred; after the step arm its entries are transferred and joined with the zero arm's. -/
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
  simp only [f0, f1, f2, r7, r6, u_lt' (show r.c < 2 ^ 64 by omega) (show r.n < 2 ^ 64 by omega), hc, ite_true, hg,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 10) = true from rfl, Bool.false_eq_true, ite_false]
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
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, r7, r8, hg, hc,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 5) = false from rfl, show (u 10 == u 10) = true from rfl,
    ite_true, show (u 0 == u 0) = true from rfl]
  rcases o15_ok (.inl rfl) N A f v r.vc hS hF hV hB (by omega) with ⟨Fz, kz, f', v', htr, ho15, hF1, hV1⟩ | herr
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
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) (u 0) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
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
    rw [ite_eq_left ((u_lt (by omega) (by omega)).mpr (by omega))] at h
    rw [show u a + u j = u (a + j) from u_add a j, show u m + u j = u (m + j) from u_add m j,
      bget_u v (by omega), bget_u v (by omega)] at h
    by_cases hv : v.getD (a + j) 0 = v.getD (m + j) 0
    · rw [ite_eq_left (by simpa using hv)] at h
      rw [show u j + u 1 = u (j + 1) from u_add j 1] at h
      by_cases hij : i = j
      · subst hij; exact hv
      · exact o44_eq n v a m (j + 1) w ha hm (by omega) (by omega) h i (by omega) hiw
    · rw [ite_eq_right (by simpa using hv)] at h; exact absurd h (by decide)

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
    show ¬ (pre.length + kz.length + i < pre.length + kz.length) by omega, ite_false,
    show ¬ (pre.length + i < pre.length) by omega, show pre.length + i < pre.length + kz.length by omega, ite_true,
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
  simp only [nfr_ne hS hB hΦ, Bool.false_eq_true, ite_false, f0, f2, f5, r7, hg, hc,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 5) = false from rfl, show (u 10 == u 10) = true from rfl,
    ite_true, show (u 1 == u 0) = false from rfl]
  rcases o15_ok (.inl rfl) N A f v r.vc hS hF hV hB (by omega) with ⟨Fs, ks, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [ho15]; simp only [f4, f6, r8, show (u 0 == u 0) = true from rfl, ite_true]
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
      have := rs_es hS0 (pre ++ kz); simpa using this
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
      simp only [hbm, ite_true]
      left; exact ⟨Fs, ks, htr, .inl hks, hend⟩
    · have hbm : (u (pre.length + kz.length + ks.length) == u (pre.length + kz.length)) = false := by
        rw [u_beq hbnd (by omega)]; exact decide_eq_false (by omega)
      simp only [hbm, Bool.false_eq_true, ite_false]
      have e1 : u (pre.length + kz.length) - u pre.length = u kz.length := by
        rw [u_sub (by omega) (by omega)]; congr 1; omega
      have e2 : u (pre.length + kz.length + ks.length) - u (pre.length + kz.length) = u ks.length := by
        rw [u_sub (by omega) (by omega)]; congr 1; omega
      rw [e1, e2, u_beq (by omega) (by omega)]
      by_cases hkk : kz.length = ks.length
      · rw [ite_eq_left (decide_eq_true hkk)]
        by_cases ho : o44 N v' (u pre.length) (u (pre.length + kz.length)) (u 0) (u kz.length) = u 1
        · have : (o44 N v' (u pre.length) (u (pre.length + kz.length)) (u 0) (u kz.length) == u 1) = true := by simp [ho]
          simp only [this, ite_true]
          left
          refine ⟨Fs, ks, htr, .inr (ks_eq_kz (pre := pre) (by omega) ?_ v' ?_ ?_), hend⟩
          · intro e he; exact hB1.2.2.2.2.2.2.2.2.1 e he
          · intro q hq; exact hV1'.2.2 q hq
          · intro i _ hi
            exact o44_eq N v' pre.length (pre.length + kz.length) 0 kz.length (by omega) (by omega) (by omega) (by omega)
              ho i (by omega) (by omega)
        · have : (o44 N v' (u pre.length) (u (pre.length + kz.length)) (u 0) (u kz.length) == u 1) = false := by rw [beq_eq_false_iff_ne]; exact ho
          simp only [this, Bool.false_eq_true, ite_false]
          right; exact herr1 _ (err_set1 (by omega)) _ _
      · rw [ite_eq_right (fun h => hkk (of_decide_eq_true h))]
        right; exact herr1 _ (err_set1 (by omega)) _ _
  · right
    revert herr; generalize o15 N s f v (u r.vc) (u A.es.length) (u 0) = z; obtain ⟨s1, f1, v1⟩ := z; intro herr
    simp only at herr ⊢
    have hl := len2 herr
    repeat' split
    all_goals first
      | exact o2_err (err_bset (by decide) (o28_err herr)) (by omega) (by omega) _
      | exact o2_err (err_bset (by decide) (err_bset (by decide) herr)) (by omega) (by omega) _
      | exact o2_err (err_bset (by decide) (err_bset (by decide) (err_set1 (by omega)))) (by omega) (by omega) _
      | exact o2_err (err_bset (by decide) (err_set1 (by omega))) (by omega) (by omega) _

/- [OwnP23] `o15` does not read register 5 (the done flag). -/
/-- equal except at register 5 -/
def Ag (s s' : Buf) : Prop := s.length = s'.length ∧ ∀ k, k ≠ 5 → s.getD k 0 = s'.getD k 0

theorem ag_get {s s' : Buf} (h : Ag s s') {k : UInt64} (hk : k.toNat ≠ 5) : bget s k = bget s' k := h.2 _ hk

theorem ag_set {s s' : Buf} (h : Ag s s') (i x : UInt64) : Ag (bset s i x) (bset s' i x) := by
  refine ⟨by simp [bset, h.1], fun k hk => ?_⟩
  simp only [bset]; rw [BufL.getD_set, BufL.getD_set, h.1, h.2 k hk]

theorem ag_o7 {s s' : Buf} (h : Ag s s') (f : Buf) (x : UInt64) : o7 s f x = o7 s' f x := by
  unfold o7; rw [ag_get h (k := 6) (by decide)]

theorem o15_ag {r : UInt64} : ∀ (n : Nat) (s s' f v : Buf) (q b : UInt64), Ag s s' →
    Ag (o15 n s f v q b r).1 (o15 n s' f v q b r).1 ∧ (o15 n s f v q b r).2 = (o15 n s' f v q b r).2 := by
  intro n; induction n with
  | zero => intro s s' f v q b h; simp only [o15]; exact ⟨ag_set (ag_set h _ _) _ _, trivial⟩
  | succ n ih =>
    intro s s' f v q b h
    rw [o15, o15]
    simp only [ag_get h (k := 8) (by decide), ag_get h (k := 2) (by decide), ag_get h (k := 6) (by decide), ag_o7 h]
    repeat' (split <;> rename_i hc <;> try simp only)
    all_goals first
      | exact ih _ _ _ _ _ _ h
      | exact ih _ _ _ _ _ _ (ag_set h _ _)
      | exact ⟨ag_set h _ _, trivial⟩
      | exact ⟨h, trivial⟩
      | exact ⟨ag_set h _ _, rfl⟩
      | exact ⟨h, rfl⟩

/- [OwnP24] the walk loop `o34` (fuel) against `Reach`: a run that ends without the error flag went
through the `Reach` target; a finished body (no frames, phase 1) stops with the done flag. -/
def run (W : WCx) (n : Nat) (σ : SB) : Buf × (Buf × Buf) := o34 n W.x σ.1 σ.2.1 σ.2.2 W.t

theorem run_step (W : WCx) (n : Nat) (σ : SB) (hn : ¬ stopped σ) : run W (n + 1) σ = run W n (stp W σ) := by
  obtain ⟨s, f, v⟩ := σ
  have h1 : ¬ bget s 1 = 1 := fun h => hn (.inl h)
  have h5 : ¬ bget s 5 = 1 := fun h => hn (.inr h)
  unfold run; rw [o34]; simp only [beq_iff_eq, h1, h5, ite_false]; rfl

theorem run_it (W : WCx) (n : Nat) : ∀ (k : Nat) (σ : SB), (∀ j < k, ¬ stopped (it W j σ)) →
    run W (n + k) σ = run W n (it W k σ)
  | 0, σ, _ => rfl
  | k + 1, σ, h => by
    rw [show n + (k + 1) = n + k + 1 by omega, run_step W _ σ (h 0 (by omega)),
      run_it W n k (stp W σ) (fun j hj => h (j + 1) (by omega))]
    rfl

theorem err_o5'' {s : Buf} (h : 2 ≤ s.length) : bget (o5 s) 1 = 1 := err_bset (by decide) (err_set1 h)

theorem run_err (W : WCx) (n : Nat) (σ : SB) (h : bget σ.1 1 = 1) : bget (run W n σ).1 1 = 1 := by
  obtain ⟨s, f, v⟩ := σ
  rcases n with _ | n
  · unfold run; rw [o34]; exact err_o5'' (len2 h)
  · unfold run; rw [o34]; simp only at h ⊢; simp only [h, beq_self_eq_true, ite_true]

theorem run_reach {W : WCx} {σ : SB} {P : SB → Prop} (h : Reach W σ P) (N : Nat) (hok : bget (run W N σ).1 1 ≠ 1) :
    ∃ k, k ≤ N ∧ P (it W k σ) ∧ run W N σ = run W (N - k) (it W k σ) := by
  obtain ⟨k, h1, h2⟩ := h
  by_cases hk : k ≤ N
  · have e := run_it W (N - k) k σ (fun j hj => (h1 j hj).1)
    rw [show N - k + k = N by omega] at e
    rcases h2 with hp | he
    · exact ⟨k, hk, hp, e⟩
    · exact absurd (by rw [e]; exact run_err W _ _ he) hok
  · have e := run_it W 0 N σ (fun j hj => (h1 j (by omega)).1)
    rw [show 0 + N = N by omega] at e
    have hl := (h1 N (by omega)).2
    refine absurd ?_ hok
    rw [e]; generalize it W N σ = τ at hl; obtain ⟨s, f, v⟩ := τ
    unfold run; rw [o34]; exact err_o5'' hl

/-- the body finished: one step sets the done flag, the loop stops -/
theorem run_fin {W : WCx} {s f v : Buf} {A : AS} (hSt : St W s f v A) (hΦ : A.Φ = []) (hp : A.ph = 1) (m : Nat)
    (hok : bget (run W m (s, f, v)).1 1 ≠ 1) : run W m (s, f, v) = (bset s 5 1, (f, v)) := by
  have hS := hSt.1
  have hl := hS.1
  have r4 := (regs hS).2.2.2.1
  have r1 := (regs hS).2.1
  rw [hΦ] at r4
  have hstp : stp W (s, f, v) = (bset s 5 1, f, v) := by
    unfold stp; simp only; rw [o30_ph1 hS hp]; unfold o32; rw [r4]; rfl
  rcases m with _ | m
  · exact absurd (by unfold run; rw [o34]; exact err_o5'' (s := s) (by omega)) hok
  rw [run_step W m _ (st_run hS), hstp] at hok ⊢
  rcases m with _ | m
  · exact absurd (by unfold run; rw [o34]; exact err_o5'' (by simp [bset]; omega)) hok
  · unfold run; rw [o34]; simp only
    have e1 : bget (bset s 5 1) 1 = 0 := by
      rw [← r1]; simp only [bget, bset]; rw [BufL.getD_set]; simp
    have e5 : bget (bset s 5 1) 5 = 1 := by
      simp only [bget, bset]; rw [BufL.getD_set]; simp; omega
    simp only [e1, e5, beq_self_eq_true, ite_true]; rfl

/- [OwnP25] the def body at the root (no frames): a plain body is a node; a LOOP body pushes the loop
frame and walks its arms from fresh flags = `OwnSpec.defOk`'s body result. -/
/-- `defOk`'s body result -/
def rootR (c : OwnSpec.Cx) (F0 : List Bool) : Nd → Option (List Nat)
  | .loop z s =>
    (chk c z F0).bind fun z0 => (tr z0.1 z0.2).bind fun z1 =>
    (chk { c with selfR := some z1.2 } s F0).bind fun s0 => (tr s0.1 s0.2).bind fun s1 =>
      if s1.2 = [] ∨ s1.2 = z1.2 then some z1.2 else none
  | b => (chk c b F0).bind fun x => (tr x.1 x.2).map fun (y : List Bool × List Nat) => y.2

theorem tr_id (F : List Bool) : ∀ (k : List Nat), (∀ e ∈ k, e ≤ 1) → tr F k = some (F, k)
  | [], _ => rfl
  | e :: k, h => by
    have he := h e (by simp)
    rw [tr, trK, ite_eq_left (show e < 4 by omega), ite_eq_left (.inl he)]
    exact congrArg (Option.map _) (tr_id F k fun x hx => h x (by simp [hx]))

/-- the body walked at the root: phase 1, no frames, entries `e` whose transfer is `defOk`'s result -/
def RootP (W : WCx) (A : AS) (b : Nd) (σ : SB) : Prop :=
  ∃ F' e, (∀ F'' ks, tr F' e = some (F'', ks) → rootR W.oc A.F b = some ks) ∧
    St W σ.1 σ.2.1 σ.2.2 { A with i := A.i + b.ser.length, F := F', es := A.es ++ e, ph := 1 }

/-- `sR` is not read by the walk, only by the spec -/
theorem St_sR {W : WCx} (x : Option (List Nat)) {s f v : Buf} {A : AS} (h : St W s f v A) : St { W with sR := x } s f v A := h

theorem St_sR' {W : WCx} (x : Option (List Nat)) {s f v : Buf} {A : AS} (h : St { W with sR := x } s f v A) : St W s f v A := h

theorem it_sR {W : WCx} (x : Option (List Nat)) : ∀ (k : Nat) (σ : SB), it { W with sR := x } k σ = it W k σ
  | 0, σ => rfl
  | k + 1, σ => by rw [it, it]; exact it_sR x k _

theorem Reach_sR {W : WCx} (x : Option (List Nat)) {σ : SB} {P : SB → Prop} (h : Reach { W with sR := x } σ P) : Reach W σ P := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k, fun j hj => ?_, ?_⟩
  · have := h1 j hj; rw [it_sR] at this; exact this
  · rw [it_sR] at h2; exact h2

theorem SI_none_nil {Φ : List Fr} {es : List Nat} (hΦ : Φ = []) (fr : Fr) (hc : fr.c ≠ 1) : SI none (Φ ++ [fr]) es := by
  subst hΦ; intro r hr; simp at hr; subst hr; exact fun h => hc h.2

theorem sim_root {W : WCx} (hsR : W.sR = none) {b : Nd} (hb : WFN b) (hnl : ∀ z st, b ≠ .loop z st) {A : AS} {s f v : Buf}
    {rest : List UInt64} (hSt : St W s f v A) (hp : A.ph = 0) (hΦ : A.Φ = []) (hx : W.x.drop A.i = b.ser ++ rest) :
    Reach W (s, f, v) (RootP W A b) := by
  have hSI : SI W.sR A.Φ A.es := by rw [hsR, hΦ]; intro r hr; simp at hr
  have hd : Reach W (s, f, v) (Done W A b) := by
    cases b with
    | const c => exact sim_const hSt hp c hx
    | loc s0 w0 => exact sim_loc hSt hp hb.1 hb.2 hx
    | bin _ a b => exact sim_bin (sim_all W a hb.1) (sim_all W b hb.2) hSt hp hSI hx
    | ite _ a b t e =>
      exact sim_ite (sim_all W a hb.1) (sim_all W b hb.2.1) (sim_all W t hb.2.2.1) (sim_all W e hb.2.2.2) hSt hp hSI hx
    | letE _ _ a b => exact sim_let (sim_all W a hb.2.2.1) (fun cs he => by subst he; exact sim_allL W cs hb.2.2.1) (sim_all W b hb.2.2.2) hb.1 hb.2.1 hSt hp hSI hx
    | pair cs => exact sim_pair (sim_allL W cs hb) hSt hp (by rw [hΦ]; intro _ _ Φ0 r h; simp at h) hSI hx
    | call _ as => exact sim_call (sim_allL W as hb.2) hSt hp hSI hb.1 hx
    | prim _ as => exact sim_prim (sim_allL W as hb.2.2) hSt hp hSI hb.1 hb.2.1 hx
    | loop z st => exact absurd rfl (hnl z st)
    | cont e => exact sim_cont (sim_all W e hb) (fun cs he => by subst he; exact sim_allL W cs hb) hSt hp hSI hx
  apply reach_mono hd
  intro σ ⟨F', en, hc, hσ⟩
  refine ⟨F', en, fun F'' ks htr => ?_, hσ⟩
  have e1 : rootR W.oc A.F b = (chk W.oc b A.F).bind fun x => (tr x.1 x.2).map fun (y : List Bool × List Nat) => y.2 := by
    cases b <;> first | rfl | exact absurd rfl (hnl _ _)
  rw [e1, hc]; simp [htr]

theorem o31_rloop {W : WCx} {s f v : Buf} {A : AS} (hS : RS W s A) (hB : Bnd W A) (hΦ : A.Φ = []) {z st : Nd}
    {rest : List UInt64} (hx : W.x.drop A.i = (Nd.loop z st).ser ++ rest) :
    o31 W.x s f v W.t = (o3 (bset (bset s (u 0) (u (A.i + 1))) (u 11) (u 2)) (u 10) (u 2) (u 0) (u 0) (u 0), (f, v)) := by
  have h0 := hdr0 hB hx (k := 0) (by simp [Nd.ser])
  rw [show u A.i + u 0 = u A.i from u_add _ 0] at h0
  simp only [Nd.ser, List.getD_cons_zero] at h0
  have r4 := (regs hS).2.2.2.1
  rw [hΦ] at r4
  unfold o31; generalize hN : 16777216 = N; revert N; apply id; intro N hN
  have r0 := (regs hS).1
  simp only [lit] at r0 h0 r4 ⊢
  simp only [r0, h0, r4, u_add]
  simp only [show (u 10 == u 1) = false from rfl, show (u 10 == u 2) = false from rfl, show (u 10 == u 3) = false from rfl,
    show (u 10 == u 4) = false from rfl, show (u 10 == u 5) = false from rfl, show (u 10 == u 6) = false from rfl,
    show (u 10 == u 8) = false from rfl, show (u 10 == u 9) = false from rfl, show (u 10 == u 10) = true from rfl,
    show (u [].length == u 0) = true from rfl, Bool.false_eq_true, ite_false, ite_true]

theorem sim_rloop {W : WCx} (hsR : W.sR = none) {z st : Nd} (hz : WFN z) (hs : WFN st) {A : AS} {s f v : Buf} {rest : List UInt64}
    (hSt : St W s f v A) (hp : A.ph = 0) (hΦ : A.Φ = []) (hF : A.F = List.replicate W.ns false)
    (hx : W.x.drop A.i = (Nd.loop z st).ser ++ rest) : Reach W (s, f, v) (RootP W A (.loop z st)) := by
  have hS := hSt.1; have hB := hSt.2.2.2.2
  have hxl := drop_len hx (by simp [Nd.ser]); simp only [Nd.ser, List.length_cons, List.length_append] at hxl
  have hx40 := hB.2.2.2.1
  have hesl := hB.2.2.2.2.2.2.2.1
  apply reach_trans (push_step hSt hp (o31_rloop hS hB hΦ (f := f) (v := v) hx) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega))
  intro σ1 h1
  apply reach_trans (ph2_loop h1 rfl (Φ0 := A.Φ) rfl rfl (by simp))
  intro σ2 h2
  have hxz : W.x.drop (A.i + 1) = z.ser ++ (st.ser ++ rest) :=
    drop_hdr (hdr := [10]) (by simpa [Nd.ser] using hx) rfl
  apply reach_trans (sim_all W z hz _ σ2.1 σ2.2.1 σ2.2.2 _ h2 rfl (by simp) (pairOK_snoc _ (.inr (by simp [Fr.set]))) (by rw [hsR]; exact SI_none_nil hΦ _ (by simp [Fr.set])) hxz)
  intro σ3 ⟨Fz0, ez, hcz, h3⟩
  apply reach_trans (ph1_loop_z h3 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]) (pre := A.es) (ez := ez) rfl
    (by simp [Fr.set]))
  intro σ4 ⟨Fz, kz, htz, h4⟩
  have hkz := tr_len' _ _ _ _ htz
  apply reach_trans (ph2_loop h4 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]))
  intro σ5 h5
  have hxs : W.x.drop (A.i + 1 + z.ser.length) = st.ser ++ rest := by rw [← List.drop_drop, hxz, List.drop_left]
  apply reach_trans (Reach_sR (some kz) (sim_all { W with sR := some kz } st hs _ σ5.1 σ5.2.1 σ5.2.2 _ (St_sR (some kz) h5) rfl
    (by simp) (pairOK_snoc _ (.inr (by simp [Fr.set]))) (by
      simp only [SI]
      rw [hΦ]; simp only [List.nil_append, List.head?_cons]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Fr.set]
      · simp [Fr.set]
      · simp [Fr.set]
      · simp [Fr.set]; have := hkz.1; omega
      · simp only [Fr.set]
        rw [List.take_of_length_le (by simp; have := hkz.1; omega), List.drop_left' (by simp)]) hxs))
  intro σ6 ⟨Fs0, es0, hcs, h6⟩
  have h6 := St_sR' _ h6
  apply reach_trans (ph1_loop_s h6 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]) (pre := A.es) (kz := kz)
    (es := es0) (by simp) (by simp [Fr.set]) (by simp [Fr.set]; omega) (by simp [Fr.set]))
  intro σ7 ⟨Fs, ks, hts, hks, h7⟩
  have hks' := tr_len' _ _ _ _ hts
  apply reach_mono (ph2_pop h7 rfl (Φ0 := A.Φ) rfl (by simp [Fr.set]) (by simp [Fr.set]))
  intro σ8 h8
  refine ⟨Fs, kz, fun F'' ks' htr => ?_, ?_⟩
  · rw [tr_id Fs kz hkz.2] at htr; simp at htr; obtain ⟨-, rfl⟩ := htr
    have hcz' : chk W.oc z (List.replicate W.ns false) = some (Fz0, ez) := hcz
    have hcs' : chk { W.oc with selfR := some kz } st (List.replicate W.ns false) = some (Fs0, es0) := hcs
    simp only [rootR, hF, hcz', Option.bind_some, htz, hcs', hts, ite_eq_left hks]
  · have e1 : A.i + (Nd.loop z st).ser.length = A.i + 1 + z.ser.length + st.ser.length := by simp [Nd.ser]; omega
    rw [e1, hΦ]; rw [hΦ] at h8; exact h8

/- [OwnP26] one verify walk `o35 … 0` of a def body = `defOk`'s body result. -/
/-- what `o35` needs: registers 1, 2, 6, 12 (body start), 13; kinds in `f`; sizes -/
def Pre (W : WCx) (s f v : Buf) (i0 : Nat) : Prop :=
  16 ≤ s.length ∧ s.length < 2 ^ 62 ∧ bget s 1 = 0 ∧ bget s 2 = u W.npw ∧ bget s 6 = u W.ns ∧ bget s 12 = u i0 ∧
  bget s 13 = u W.ps.length ∧ 2 * W.ns ≤ f.length ∧ f.length < 2 ^ 62 ∧ (∀ q < W.ns, f.getD q 0 = u (W.K.getD q 0)) ∧
  v.length < 2 ^ 62 ∧ RT W ∧ W.ns < 2 ^ 20 ∧ W.npw ≤ W.ns ∧ (∀ k ∈ W.K, k ≤ 2) ∧ W.x.length < 2 ^ 40 ∧ i0 < 2 ^ 40

def A0 (i0 ns : Nat) : AS := ⟨i0, [], List.replicate ns false, [], [], 0⟩

theorem st0 {W : WCx} {s f v : Buf} {i0 : Nat} (hP : Pre W s f v i0) :
    St W (bset (bset (bset (bset (bset (bset (bset (bset s (u 0) (u i0)) (u 4) (u 0)) (u 5) (u 0)) (u 7) (u 0)) (u 8) (u 0))
      (u 10) (u 0)) (u 11) (u 0)) (u 9) (u 0)) (o22 16777216 f (u W.ns) (u W.ns) (u 0) (u W.ns) (u 3)) v (A0 i0 W.ns) := by
  obtain ⟨hl, hl2, h1, h2, h6, h12, h13, hf, hf2, hK, hv, hT, hns, hnpw, hK2, hx, hi0⟩ := hP
  simp only [lit] at h1 h2 h6 h13
  rw [bget_u s (by omega)] at h1 h2 h6 h13
  have z := o22_zero 16777216 f W.ns W.ns 0 W.ns (by omega) hf2 (by omega) (by omega) (by omega)
  refine ⟨⟨by simp [bset, A0]; omega, by simp [bset]; omega, fun k x hk => ?_, fun j hj => by simp [A0] at hj⟩,
    ⟨by simp [A0], by simp [A0], by rw [z.1]; simp [A0]; omega, by rw [z.1]; exact hf2, fun q hq => ?_, fun q hq => ?_,
      fun j hj => by simp [A0] at hj⟩,
    ⟨by simp [A0], hv, fun j hj => by simp [A0] at hj⟩, hT,
    ⟨hns, hnpw, hK2, hx, hi0, by simp [A0], by simp [A0], by simp [A0], by simp [A0], by simp [A0], by simp [A0]⟩⟩
  · have hk16 : k < 16 := by
      have := (List.getElem?_eq_some_iff.mp hk).1; simpa [regL_len] using this
    have hu : (u i0).toNat = i0 := u_toNat (by omega)
    simp only [List.getD_eq_getElem?_getD] at h1 h2 h6 h13
    have l0 : 0 < s.length := by omega
    have l4 : 4 < s.length := by omega
    have l5 : 5 < s.length := by omega
    have l7 : 7 < s.length := by omega
    have l8 : 8 < s.length := by omega
    have l9 : 9 < s.length := by omega
    have l10 : 10 < s.length := by omega
    have l11 : 11 < s.length := by omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
      k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [regL, A0] at hk <;> subst hk <;> simp [bset, show (u 0).toNat = 0 from rfl, show (u 4).toNat = 4 from rfl, show (u 5).toNat = 5 from rfl, show (u 7).toNat = 7 from rfl, show (u 8).toNat = 8 from rfl, show (u 9).toNat = 9 from rfl, show (u 10).toNat = 10 from rfl, show (u 11).toNat = 11 from rfl, l0, l4, l5, l7, l8, l10, l11, h1, h2, h6, h13] <;> rfl
  · rw [z.2, ite_eq_right (by omega)]; exact hK q hq
  · rw [z.2, ite_eq_left (by omega)]; simp [A0, List.getD_eq_getElem?_getD, hq, b2n]; rfl

/-- a def body: a LOOP's arms, or a WF node -/
def WFB : Nd → Prop
  | .loop z s => WFN z ∧ WFN s
  | b => WFN b

theorem wfb_n {b : Nd} (hnl : ∀ z st, b ≠ .loop z st) (hb : WFB b) : WFN b := by
  cases b <;> first | exact hb | exact absurd rfl (hnl _ _)

theorem ag_b5 (s : Buf) : Ag (bset s 5 1) s := by
  refine ⟨by simp [bset], fun k hk => ?_⟩
  simp only [bset]; rw [BufL.getD_set]; simp only [show (5 : UInt64).toNat = 5 from rfl]; rw [ite_eq_right (by omega)]

/-- what `o35` leaves: cursor after the body, the result entries `ks` in `v[0, |ks|)`, kinds kept, sizes -/
def Post (W : WCx) (r : Buf × (Buf × Buf)) (i1 : Nat) (ks : List Nat) : Prop :=
  16 ≤ r.1.length ∧ r.1.length < 2 ^ 62 ∧ bget r.1 0 = u i1 ∧ bget r.1 1 = 0 ∧ bget r.1 7 = u ks.length ∧
  bget r.1 13 = u W.ps.length ∧ r.2.1.length < 2 ^ 62 ∧ (∀ q < W.ns, r.2.1.getD q 0 = u (W.K.getD q 0)) ∧
  2 * W.ns ≤ r.2.1.length ∧ r.2.2.length < 2 ^ 62 ∧ (∀ j < ks.length, r.2.2.getD j 0 = u (ks.getD j 0)) ∧
  ks.length ≤ 2 ^ 24 ∧ ∀ e ∈ ks, e ≤ 1

theorem o35_ok {W : WCx} (hsR : W.sR = none) {s f v : Buf} {i0 : Nat} (hP : Pre W s f v i0) {b : Nd} (hb : WFB b) {rest : List UInt64}
    (hx : W.x.drop i0 = b.ser ++ rest) (hok : bget (o35 W.x s f v W.t 0).1 1 ≠ 1) :
    ∃ ks, rootR W.oc (List.replicate W.ns false) b = some ks ∧ Post W (o35 W.x s f v W.t 0) (i0 + b.ser.length) ks := by
  have hSt0 := st0 hP
  obtain ⟨-, -, -, -, h6, h12, -⟩ := hP
  generalize hs1 : bset (bset (bset (bset (bset (bset (bset (bset s (u 0) (u i0)) (u 4) (u 0)) (u 5) (u 0)) (u 7) (u 0))
      (u 8) (u 0)) (u 10) (u 0)) (u 11) (u 0)) (u 9) (u 0) = s1 at hSt0
  generalize hf1 : o22 16777216 f (u W.ns) (u W.ns) (u 0) (u W.ns) (u 3) = f1 at hSt0
  have e : o35 W.x s f v W.t 0 = (match run W 16777216 (s1, f1, v) with
      | (s2, (f2, v2)) => if bget s2 1 == 1 then (s2, (f2, v2)) else o15 16777216 s2 f2 v2 0 (bget s2 7) 0) := by
    rw [← hs1, ← hf1]; unfold o35 run; simp only [h6, h12]; rfl
  have hR : Reach W (s1, f1, v) (RootP W (A0 i0 W.ns) b) := by
    by_cases hl : ∃ z st, b = .loop z st
    · obtain ⟨z, st, rfl⟩ := hl; exact sim_rloop hsR hb.1 hb.2 hSt0 rfl rfl rfl hx
    · have hnl : ∀ z st, b ≠ .loop z st := fun z st h => hl ⟨z, st, h⟩
      exact sim_root hsR (wfb_n hnl hb) hnl hSt0 rfl rfl hx
  have hok1 : bget (run W 16777216 (s1, f1, v)).1 1 ≠ 1 := by
    intro h; apply hok; rw [e]; revert h; generalize run W 16777216 (s1, f1, v) = R; obtain ⟨s2, f2, v2⟩ := R
    intro h; simp only at h ⊢; simp [h]
  obtain ⟨k, -, ⟨F', en, himp, hSk⟩, hrun⟩ := run_reach hR 16777216 hok1
  revert hSk hrun; generalize it W k (s1, f1, v) = σk; obtain ⟨sk, fk, vk⟩ := σk; intro hrun hSk
  have hfin := run_fin hSk rfl rfl (16777216 - k) (by rw [← hrun]; exact hok1)
  rw [hrun, hfin] at e
  obtain ⟨hS, hF, hV, hT, hB⟩ := hSk
  have r := regs hS
  simp only [lit] at r
  have g1 : bget (bset sk 5 1) 1 = 0 := by rw [ag_get (ag_b5 sk) (k := 1) (by decide)]; exact (by simpa using r.2.1 : bget sk (u 1) = u 0)
  have g7 : bget (bset sk 5 1) 7 = u en.length := by
    rw [ag_get (ag_b5 sk) (k := 7) (by decide)]; exact (by simpa [A0] using r.2.2.2.2.2.2.1 : bget sk (u 7) = u en.length)
  simp only [g1, g7, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false] at e
  have hag := o15_ag (r := 0) 16777216 (bset sk 5 1) sk fk vk 0 (u en.length) (ag_b5 sk)
  have hesl : ({ A0 i0 W.ns with i := i0 + b.ser.length, F := F', es := (A0 i0 W.ns).es ++ en, ph := 1 } : AS).es.length
      = en.length := by simp [A0]
  rcases o15_ok (.inl rfl) 16777216 _ fk vk 0 hS hF hV hB (by omega) with ⟨F'', ks, f', v', htr, ho15, hF1, hV1⟩ | herr
  · rw [hesl, show (0 : UInt64) = u 0 from rfl] at *
    rw [ho15] at hag
    simp only [A0, List.nil_append, List.drop_zero, List.take_zero] at htr hV1 hF1 hB himp
    obtain ⟨hkl, hk1⟩ := tr_len' _ _ _ _ htr
    refine ⟨ks, himp F'' ks htr, ?_⟩
    rw [e]
    obtain ⟨ha, hsnd⟩ := hag
    revert ha hsnd; generalize o15 16777216 (bset sk 5 1) fk vk (u 0) (u en.length) (u 0) = R; obtain ⟨s', f'', v''⟩ := R
    intro ha hsnd; simp only [Prod.mk.injEq] at ha hsnd; obtain ⟨rfl, rfl⟩ := hsnd
    simp only [Post]
    have hl16 := hS.1
    have ag0 := ag_get ha (k := 0) (by decide)
    have ag1 := ag_get ha (k := 1) (by decide)
    have ag7 := ag_get ha (k := 7) (by decide)
    have ag13 := ag_get ha (k := 13) (by decide)
    refine ⟨by rw [ha.1]; simp [A0] at hl16 ⊢; omega, by rw [ha.1]; simp; exact hS.2.1, ?_, ?_, ?_, ?_,
      hF1.2.2.2.1, hF1.2.2.2.2.1, by have := hF1.2.2.1; simp at this; omega, hV1.2.1, fun j hj => ?_, by
        have := hB.2.2.2.2.2.2.2.1; simp at this; omega, hk1⟩
    · rw [ag0]; simpa [A0, lit] using r.1
    · rw [ag1]; simpa [lit] using r.2.1
    · rw [ag7]; simpa [A0, hkl, lit] using r.2.2.2.2.2.2.1
    · rw [ag13]; simpa [lit] using r.2.2.2.2.2.2.2.2.2.2
    · have := hV1.2.2 j (by simpa using hj); simpa using this
  · exfalso; apply hok; rw [e]
    rw [hesl] at herr
    rw [ag_get hag.1 (k := 1) (by decide)]; exact herr

end OwnP
