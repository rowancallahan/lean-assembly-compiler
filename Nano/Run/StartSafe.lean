/- Machine bridge (Opus box E): the start code's runs are SAFE (`SimW.SStarX`), so `JT.gsim` lifts them to
the target machine.  Layout facts: the a2 save cells are work cells, the code is short enough for Gen's jumps. -/
import Nano.Run.StartRun
import Nano.Run.JLay
namespace Templates
open CallProbe SimW

theorem start_setupX {K : LayW} {C : List J} {S w : Nat} (h0 : At C 0 (stubJ S)) (hS : At C S (startJ S w))
    (s0 : St) {E0 : Nat} (hE0 : ((s0.x 2 >>> 3) <<< 3).toNat = E0 + 8) (z0 : s0.x 0 = 0) (h62 : E0 < 2 ^ 62)
    (hroom : (s0.x 12).toNat + 240 ≤ E0) (hwR : wok K E0)
    (hw : ∀ i, i < 30 → wok K ((s0.x 12).toNat + 8 * i)) (hbase : s0.b = K.base) (hcb : s0.b + s0.lo (S + 14) < 2 ^ 64)
    (hCl : S + 43 ≤ C.length) (hC18 : C.length < 2 ^ 18) (hwl : w < C.length) :
    ∃ s1, SStarX K C (0, s0) (w, s1) ∧ Entry s0 s1 S E0 := by
  have n27 : nSizes = 27 := rfl
  have c := fun j (hj : j < 43) => At.at hS j (by rw [startJ_len]; exact hj)
  have j0 : C[0]? = some (.jal 0 (S : Int)) := by simpa [stubJ] using At.at h0 0 (by simp [stubJ])
  have hI := (stub_routines h0).init
  have l100 : 100 < C.length := (List.getElem?_eq_some_iff.1 (hI 0 (by simp [initT]))).1
  simp only [startJ, List.cons_append] at c
  have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega); have c3 := c 3 (by omega)
  have c4 := c 4 (by omega); have c8 := c 8 (by omega); have c9 := c 9 (by omega); have c10 := c 10 (by omega)
  have c11 := c 11 (by omega); have c12 := c 12 (by omega); have c13 := c 13 (by omega); have c14 := c 14 (by omega)
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2 c3 c4 c8 c9 c10 c11 c12 c13 c14
  have lt12 := (s0.x 12).toNat_lt
  have w0 := hw 0 (by decide); have w8 := hw 1 (by decide)
  -- the state in front of the call of `initT`
  let s1 : St := ⟨upd (upd (upd (upd s0.x 30 (UInt64.ofNat ((s0.x 12).toNat + 240))) 31 (UInt64.ofNat E0)) 28 (s0.x 10)) 29 (s0.x 11),
    upd (upd (upd s0.m E0 (s0.x 14)) (s0.x 12).toNat (s0.x 1)) ((s0.x 12).toNat + 8) (s0.x 8), s0.b, s0.ly⟩
  have r1 : SStarX K C (0, s0) (S + 13, s1) := by
    refine SStarX.jmp j0 S (by omega) (by omega) ?_
    refine SStarX.addi c0 ((s0.x 12).toNat + 240) (by omega) (by omega) (by decide) ?_
    refine .head (by simp [SafeX, c1]) (by simp [step, c1]; rfl) ?_
    refine SStarX.slli c2 (by decide) ?_
    have fin : ∀ s : St, s = s1 → SStarX K C (S + 13, s) (S + 13, s1) := fun s h => h ▸ .refl _
    refine SStarX.addi c3 E0 (by show (((s0.x 2 >>> 3) <<< 3).toNat : Int) + (-8) = E0; omega) (by omega) (by decide) ?_
    refine SStarX.bgeu (off := 4) c4 (by decide) (fun _ => ?_) (fun q => absurd q (by
      simp [CallProbe.wr, CallProbe.upd, put, UInt64.toNat_ofNat'] at hroom ⊢; omega))
    refine SStarX.sd c8 E0 (by simp [CallProbe.wr, CallProbe.upd, put]; omega) hwR (by decide) ?_
    refine SStarX.sd c9 (s0.x 12).toNat (by simp [CallProbe.wr, CallProbe.upd]) w0 (by decide) ?_
    refine SStarX.sd c10 ((s0.x 12).toNat + 8) (by simp [CallProbe.wr, CallProbe.upd]) w8 (by decide) ?_
    refine SStarX.addi c11 (s0.x 10).toNat (by simp [CallProbe.wr, CallProbe.upd]) (s0.x 10).toNat_lt (by decide) ?_
    refine SStarX.addi c12 (s0.x 11).toNat (by simp [CallProbe.wr, CallProbe.upd]) (s0.x 11).toNat_lt (by decide) ?_
    refine fin _ ?_
    simp only [s1, put, poke, CallProbe.wr, St.mk.injEq, and_true]
    refine ⟨?_, ?_, rfl, rfl⟩
    · funext r
      by_cases e28 : r = 28 <;> by_cases e29 : r = 29 <;> by_cases e30 : r = 30 <;> by_cases e31 : r = 31 <;> simp [CallProbe.upd, e28, e29, e30, e31] <;> omega
    · funext a; simp [CallProbe.upd]
  obtain ⟨s2, R, hm, hx⟩ := init_HI (KL := K) (hb := (s0.x 12).toNat + 16) (s := link s1 (S + 13)) hI hC18 (by omega) (fun i hi => by
    rw [show (s0.x 12).toNat + 16 + 8 * i = (s0.x 12).toNat + 8 * (i + 2) by omega]; exact hw _ (by omega)) (by simp [link, s1, CallProbe.upd, z0]) (by simp [link, s1, CallProbe.upd])
  have r2 := call_run (pc := S + 13) (s := s1) c13 hcb hbase.symm l100 hC18 R
  have e2b : s2.b = s0.b := r2.star.b
  have e2l : s2.ly = s0.ly := r2.star.w
  have x2 : ∀ r, r ≠ 1 → r ≠ 5 → r ≠ 6 → s2.x r = s1.x r := fun r h1 h5 h6 => by rw [hx r h5 h6]; simp [link, h1]
  refine ⟨link s2 (S + 14), (r1.trans r2).trans (.head (by simp only [SafeX, c14]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega) (by
    rw [s_jal c14, wr_put (by decide)]; simp only [link]; congr 2; omega) (.refl _)), ?_⟩
  constructor
  · simp [link, x2, s1, CallProbe.upd, z0]
  · simp [link, e2b, St.w_eq e2l]
  all_goals first
    | (simp [link, x2, s1, CallProbe.upd]; done)
    | (show s2.m = _; rw [hm]; rfl)
    | exact e2b
    | exact e2l

theorem copy_loopX {KL : LayW} {C : List J} {L : Nat} (hL : At C L loopJ) (hLC : L + 7 ≤ C.length) (K : Nat → Prop) :
    ∀ (r : Nat) (s : St), s.x 0 = 0 → s.x 7 = UInt64.ofNat r → r < 2 ^ 64 →
    (s.x 6).toNat + 8 * r < 2 ^ 64 → (s.x 14).toNat + r < 2 ^ 64 →
    (∀ i, i < r → ¬ K ((s.x 14).toNat + i - ((s.x 14).toNat + i) % 8)) → (∀ i, i < r → K ((s.x 6).toNat + 8 * i)) →
    (∀ i, i < r → wok KL ((s.x 6).toNat + 8 * i)) →
    (∀ i, i < r → sok KL ((s.x 14).toNat + i)) →
    ∃ s', SStarX KL C (L, s) (L + 7, s') ∧ s'.b = s.b ∧ (∀ c, K c → s'.m c = s.m c) ∧
      (∀ i, i < r → lbm s'.m ((s.x 14).toNat + i) = s.m ((s.x 6).toNat + 8 * i) &&& 255) ∧
      (∀ a, ¬ ((s.x 14).toNat ≤ a ∧ a < (s.x 14).toNat + r) → lbm s'.m a = lbm s.m a) ∧
      (∀ k, k ≠ 6 → k ≠ 7 → k ≠ 14 → k ≠ 15 → s'.x k = s.x k) := by
  have c := fun j (hj : j < 7) => At.at hL j (by simp [loopJ]; exact hj)
  simp only [loopJ] at c
  have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega); have c3 := c 3 (by omega)
  have c4 := c 4 (by omega); have c5 := c 5 (by omega); have c6 := c 6 (by omega)
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at c0 c1 c2 c3 c4 c5 c6
  have hd : ∀ {a b c}, SafeX KL C a → step C a = some b → SStarX KL C b c → SStarX KL C a c :=
    fun h0 h1 h2 => .head h0 h1 h2
  have sJ : ∀ {s : St}, step C (L + 6, s) = some (L, s) := by
    intro s; rw [s_jal c6]; simp [CallProbe.wr]; omega
  intro r
  induction r with
  | zero =>
    intro s z0 h7 _ _ _ _ _ _ _
    refine ⟨s, hd (by simp only [SafeX]; simp [c0]) ?_ (.refl _), rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
    have : s.x 7 = s.x 0 := by rw [h7, z0]; rfl
    simp [step, c0, this]; omega
  | succ r ih =>
    intro s z0 h7 hr h6 h14 hK hR hW6 hW14
    let p := (s.x 6).toNat
    let q := (s.x 14).toNat
    let s5 : St := ⟨upd (upd (upd (upd s.x 15 (s.m p)) 6 (s.x 6 + 8)) 14 (s.x 14 + 1)) 7
      (UInt64.ofNat r), sbm s.m q (s.m p), s.b, s.ly⟩
    have ne : s.x 7 ≠ s.x 0 := by
      rw [h7, z0]; intro h; have := congrArg UInt64.toNat h; simp at this; omega
    have w60 := hW6 0 (by omega); have w140 := hW14 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at w60 w140
    have l6 := (s.x 6).toNat_lt; have l14 := (s.x 14).toNat_lt
    obtain ⟨sX, hX, eX⟩ : ∃ sX, SStarX KL C (L, s) (L, sX) ∧ sX = s5 := by
      refine ⟨_, hd ?_ (by simp [step, c0, ne]; rfl) (hd ?_ (s_ld c1) (hd ?_ (by simp [step, c2]; rfl) (hd ?_ (s_addi c3)
        (hd ?_ (s_addi c4) (hd ?_ (s_addi c5) (hd ?_ sJ (.refl _))))))), ?_⟩
      rotate_left 7
      have e0 : ∀ v : UInt64, ea v 0 = v.toNat := by intro v; simp [ea]
      have e8 : ∀ v : UInt64, ea v 8 = v.toNat + 8 := by intro v; simp [ea]; omega
      have e1 : ∀ v : UInt64, ea v 1 = v.toNat + 1 := by intro v; simp [ea]
      have em : ea (UInt64.ofNat r + 1) (-1) = r := by
        have : (UInt64.ofNat r + 1).toNat = r + 1 := by simp [UInt64.toNat_add, UInt64.toNat_ofNat]; omega
        simp [ea, this]; omega
      simp [CallProbe.wr, s5, e0, e8, e1, em, h7, upd_same, upd_other, p, q]
      all_goals simp only [SafeX]
      all_goals simp [c0, c1, c2, c3, c4, c5, c6, CallProbe.wr, upd_same, upd_other, h7]
      all_goals try (rw [show ea (s.x 6) 0 = (s.x 6).toNat by simp [ea]]; exact w60)
      all_goals try (rw [show ea (s.x 14) 0 = (s.x 14).toNat by simp [ea]]; exact w140)
      all_goals omega
    subst eX
    have t6 : (s5.x 6).toNat = p + 8 := by simp [s5, upd_same, upd_other, UInt64.toNat_add, p]; omega
    have t14 : (s5.x 14).toNat = q + 1 := by simp [s5, upd_same, upd_other, UInt64.toNat_add, q]; omega
    obtain ⟨s', hs, hb, hKm, hby, hout, hx⟩ := ih s5 (by simp [s5, upd_other, z0]) (by simp [s5, upd_same])
      (by omega) (by rw [t6]; omega) (by rw [t14]; omega)
      (fun i hi => by rw [t14]; have := hK (i + 1) (by omega); rwa [show q + 1 + i = (s.x 14).toNat + (i + 1) by omega])
      (fun i hi => by rw [t6]; have := hR (i + 1) (by omega); rwa [show p + 8 + 8 * i = (s.x 6).toNat + 8 * (i + 1) by omega])
      (fun i hi => by rw [t6]; have := hW6 (i + 1) (by omega); rwa [show p + 8 + 8 * i = (s.x 6).toNat + 8 * (i + 1) by omega])
      (fun i hi => by rw [t14]; have := hW14 (i + 1) (by omega); rwa [show q + 1 + i = (s.x 14).toNat + (i + 1) by omega])
    have hK0 := hK 0 (by omega); simp only [Nat.add_zero] at hK0
    refine ⟨s', hX.trans hs, hb, fun c hc => ?_, fun i hi => ?_, fun a ha => ?_, fun k k6 k7 k14 k15 => ?_⟩
    · rw [hKm c hc]; exact sbm_other _ _ _ _ (fun h => hK0 (h ▸ hc))
    · rcases i with _ | i
      · show lbm s'.m (q + 0) = s.m (p + 8 * 0) &&& 255
        rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero, hout q (by rw [t14]; omega)]; exact lbm_sbm_same _ _ _
      · have e := hby i (by omega); rw [t14, t6] at e
        show lbm s'.m (q + (i + 1)) = s.m (p + 8 * (i + 1)) &&& 255
        rw [show q + (i + 1) = q + 1 + i by omega, e]
        show sbm s.m q (s.m p) _ &&& 255 = _
        rw [sbm_other _ _ _ _ (fun h => hK0 (h ▸ ?_))]
        · congr 2; omega
        · have := hR (i + 1) (by omega); rwa [show p + 8 + 8 * i = (s.x 6).toNat + 8 * (i + 1) by omega]
    · rw [hout a (by rw [t14]; omega)]
      exact lbm_sbm_other _ _ _ _ (by omega)
    · rw [hx k k6 k7 k14 k15]; simp [s5, upd_other, k6, k7, k14, k15]


theorem start_tailX {KL : LayW} {C : List J} {S w : Nat} (hS : At C S (startJ S w)) (s2 : St) (z0 : s2.x 0 = 0)
    (hA : (s2.x 12).toNat + 8 < 2 ^ 64)
    (hP : (s2.m (s2.x 31).toNat).toNat + 16 + 8 * (s2.m (s2.m (s2.x 31).toNat).toNat).toNat < 2 ^ 64)
    (hQ : (s2.x 13).toNat + (s2.m (s2.m (s2.x 31).toNat).toNat).toNat < 2 ^ 64)
    (hdis : ∀ i, i < (s2.m (s2.m (s2.x 31).toNat).toNat).toNat →
      ¬ KeepT (s2.x 12).toNat (s2.m (s2.x 31).toNat).toNat (s2.m (s2.m (s2.x 31).toNat).toNat).toNat
        ((s2.x 13).toNat + i - ((s2.x 13).toNat + i) % 8))
    (hfit : (s2.m (s2.m (s2.x 31).toNat).toNat).toNat ≤ (s2.m ((s2.x 31).toNat + 8)).toNat) (hwR : wok KL ((s2.x 31).toNat + 8))
    (hCl : S + 43 ≤ C.length) (hw31 : wok KL (s2.x 31).toNat) (hwP : wok KL (s2.m (s2.x 31).toNat).toNat)
    (hwA0 : wok KL (s2.x 12).toNat) (hwA8 : wok KL ((s2.x 12).toNat + 8))
    (hwB : ∀ i, i < (s2.m (s2.m (s2.x 31).toNat).toNat).toNat → wok KL ((s2.m (s2.x 31).toNat).toNat + 16 + 8 * i))
    (hwO : ∀ i, i < (s2.m (s2.m (s2.x 31).toNat).toNat).toNat →
      sok KL ((s2.x 13).toNat + i)) :
    ∃ s3, SStarX KL C (S + 15, s2) (S + 37, s3) ∧ C[S + 37]? = some (.jalr 0 1) ∧ s3.b = s2.b ∧
      s3.x 1 = s2.m (s2.x 12).toNat ∧ s3.x 8 = s2.m ((s2.x 12).toNat + 8) ∧ s3.x 2 = s2.x 2 ∧
      s3.x 10 = (if s2.m (s2.m (s2.x 31).toNat).toNat = 0 then 1 else 0) ∧
      s3.x 11 = s2.m (s2.m (s2.x 31).toNat).toNat ∧
      (∀ i, i < (s2.m (s2.m (s2.x 31).toNat).toNat).toNat →
        lbm s3.m ((s2.x 13).toNat + i) = s2.m ((s2.m (s2.x 31).toNat).toNat + 16 + 8 * i) &&& 255) := by
  have c12 : C[S + 15]? = some (.ld 5 31 0) := (At.at hS 15 (by rw [startJ_len]; decide)).trans rfl
  have c13 : C[S + 16]? = some (.ld 7 5 0) := (At.at hS 16 (by rw [startJ_len]; decide)).trans rfl
  have cR : C[S + 17]? = some (.ld 30 31 8) := (At.at hS 17 (by rw [startJ_len]; decide)).trans rfl
  have cB : C[S + 18]? = some (.bgeu 30 7 2) := (At.at hS 18 (by rw [startJ_len]; decide)).trans rfl
  have c14 : C[S + 20]? = some (.bne 7 0 4) := (At.at hS 20 (by rw [startJ_len]; decide)).trans rfl
  have c15 : C[S + 21]? = some (.addi 10 0 1) := (At.at hS 21 (by rw [startJ_len]; decide)).trans rfl
  have c16 : C[S + 22]? = some (.addi 11 0 0) := (At.at hS 22 (by rw [startJ_len]; decide)).trans rfl
  have c17 : C[S + 23]? = some (.jal 0 12) := (At.at hS 23 (by rw [startJ_len]; decide)).trans rfl
  have c18 : C[S + 24]? = some (.addi 11 7 0) := (At.at hS 24 (by rw [startJ_len]; decide)).trans rfl
  have c19 : C[S + 25]? = some (.addi 6 5 16) := (At.at hS 25 (by rw [startJ_len]; decide)).trans rfl
  have c20 : C[S + 26]? = some (.addi 14 13 0) := (At.at hS 26 (by rw [startJ_len]; decide)).trans rfl
  have c28 : C[S + 34]? = some (.addi 10 0 0) := (At.at hS 34 (by rw [startJ_len]; decide)).trans rfl
  have c29 : C[S + 35]? = some (.ld 1 12 0) := (At.at hS 35 (by rw [startJ_len]; decide)).trans rfl
  have c30 : C[S + 36]? = some (.ld 8 12 8) := (At.at hS 36 (by rw [startJ_len]; decide)).trans rfl
  have c31 : C[S + 37]? = some (.jalr 0 1) := (At.at hS 37 (by rw [startJ_len]; decide)).trans rfl
  have hL : At C (S + 27) loopJ := At.dt hS 27 7 (by rw [startJ_len]; decide)
  have hd : ∀ {a b c}, SafeX KL C a → step C a = some b → SStarX KL C b c → SStarX KL C a c :=
    fun h0 h1 h2 => .head h0 h1 h2
  have spc : ∀ {a : Nat × St} {p p' : Nat} {t : St}, SStarX KL C a (p, t) → p = p' → SStarX KL C a (p', t) :=
    fun h e => e ▸ h
  have e0 : ∀ v : UInt64, ea v 0 = v.toNat := by intro v; simp [ea]
  have e8 : ∀ v : UInt64, ea v 8 = v.toNat + 8 := by intro v; simp [ea]; omega
  have e16 : ∀ v : UInt64, ea v 16 = v.toNat + 16 := by intro v; simp [ea]; omega
  generalize hPd : s2.m (s2.x 31).toNat = P at *
  generalize hNd : s2.m P.toNat = N at *
  generalize hRd : s2.m ((s2.x 31).toNat + 8) = R at *
  -- the common exit: S+30 .. S+32
  have ex : ∀ s : St, s.b = s2.b → s.x 0 = 0 → s.x 12 = s2.x 12 → s.m (s2.x 12).toNat = s2.m (s2.x 12).toNat →
      s.m ((s2.x 12).toNat + 8) = s2.m ((s2.x 12).toNat + 8) →
      ∃ s3, SStarX KL C (S + 35, s) (S + 37, s3) ∧ s3.b = s2.b ∧
        s3.x 1 = s2.m (s2.x 12).toNat ∧ s3.x 8 = s2.m ((s2.x 12).toNat + 8) ∧ s3.m = s.m ∧
        ∀ k, k ≠ 1 → k ≠ 8 → s3.x k = s.x k := by
    intro s hb _ h12 m0 m8
    refine ⟨_, spc (hd ?_ (s_ld c29) (hd ?_ (s_ld (by simpa using c30)) (.refl _))) ?_, ?_⟩
    rotate_left 2
    · omega
    · simp [CallProbe.wr, upd_same, upd_other, e0, e8, h12, m0, m8, hb]
      intro k k1 k8; simp [upd, k1, k8]
    all_goals simp only [SafeX]
    all_goals simp [c29, c30, CallProbe.wr, upd_other, e0, e8, h12, m0, hb]
    all_goals first | exact hwA0 | exact ⟨by omega, hwA8⟩
  let sa : St := ⟨upd (upd (upd s2.x 5 P) 7 N) 30 R, s2.m, s2.b, s2.ly⟩
  obtain ⟨sX, hX, eX⟩ : ∃ sX, SStarX KL C (S + 15, s2) (S + 20, sX) ∧ sX = sa := by
    exact ⟨_, SStarX.ld c12 (s2.x 31).toNat (by simp) hw31 (by decide) (SStarX.ld c13 P.toNat (by simp [put, hPd, CallProbe.upd]) hwP (by decide)
      (SStarX.ld cR ((s2.x 31).toNat + 8) (by simp [put, CallProbe.upd]) hwR (by decide) (SStarX.bgeu (off := 2) cB (by decide) (fun _ => .refl _)
        (fun q => by exfalso; simp [put, CallProbe.upd, hPd, hNd, hRd] at q; omega)))), by simp [put, sa, hPd, hNd, hRd]⟩
  subst eX
  by_cases hN : N = 0
  · let sb : St := ⟨upd (upd sa.x 10 1) 11 0, s2.m, s2.b, s2.ly⟩
    have bn : step C (S + 20, sa) = some (S + 21, sa) := by simp [step, c14, sa, upd_same, upd_other, z0, hN]
    obtain ⟨sY, hY, eY⟩ : ∃ sY, SStarX KL C (S + 20, sa) (S + 35, sY) ∧ sY = sb := by
      refine ⟨_, hd ?_ bn (hd ?_ (s_addi (by simpa using c15))
        (hd ?_ (s_addi (by simpa using c16)) (hd ?_ (Star.pc_step (s_jal (by simpa using c17)) ?_) (.refl _)))), ?_⟩
      rotate_left 4
      · omega
      · simp [CallProbe.wr, sb, sa, z0, upd_other, ea]
      all_goals simp only [SafeX]
      all_goals simp [c14, c15, c16, c17, CallProbe.wr, upd_other]
      all_goals first | (simp [sa, upd, z0]; done) | omega
    subst eY
    obtain ⟨s3, h3, b3, x1, x8, -, xk⟩ := ex sb rfl (by simp [sb, sa, upd, z0]) (by simp [sb, sa, upd]) rfl rfl
    refine ⟨s3, hX.trans (hY.trans h3), c31, b3, x1, x8, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [xk 2 (by omega) (by omega)]; simp [sb, sa, upd]
    · rw [xk 10 (by omega) (by omega), ite_eq_left hN]; simp [sb, upd]
    · rw [xk 11 (by omega) (by omega), hN]; simp [sb, upd]
    · subst hN; simp at hi
  · let sc : St := ⟨upd (upd (upd sa.x 11 N) 6 (P + 16)) 14 (s2.x 13), s2.m, s2.b, s2.ly⟩
    have bn : step C (S + 20, sa) = some (S + 24, sa) := by
      simp [step, c14, sa, upd_same, upd_other, z0, hN]; omega
    obtain ⟨sY, hY, eY⟩ : ∃ sY, SStarX KL C (S + 20, sa) (S + 27, sY) ∧ sY = sc := by
      refine ⟨_, hd ?_ bn (hd ?_ (s_addi c18) (hd ?_ (s_addi (by simpa using c19)) (hd ?_ (s_addi (by simpa using c20)) (.refl _)))),
        ?_⟩
      rotate_left 4
      · simp [CallProbe.wr, sc, sa, e0, e16, upd_same, upd_other]
      all_goals simp only [SafeX]
      all_goals simp [c14, c18, c19, c20, CallProbe.wr, upd_other, e0, e16]
      all_goals have l13 := (s2.x 13).toNat_lt
      all_goals have lN := N.toNat_lt
      all_goals simp [sa, upd]
      all_goals omega
    subst eY
    have t6 : (sc.x 6).toNat = P.toNat + 16 := by simp [sc, upd, UInt64.toNat_add]; omega
    have t14 : (sc.x 14).toNat = (s2.x 13).toNat := by simp [sc, upd]
    obtain ⟨sd, hD, bd, md, byd, -, xd⟩ := copy_loopX (KL := KL) hL (by omega) (KeepT (s2.x 12).toNat P.toNat N.toNat) N.toNat sc
      (by simp [sc, sa, upd, z0]) (by simp [sc, sa, upd]) N.toNat_lt (by rw [t6]; omega) (by rw [t14]; omega)
      (fun i hi => by rw [t14]; exact hdis i hi) (fun i _ => by rw [t6]; exact Or.inr (Or.inr ⟨i, by omega, rfl⟩))
      (fun i hi => by rw [t6]; exact hwB i hi) (fun i hi => by rw [t14]; exact hwO i hi)
    have a28 := s_addi (s := sd) c28
    have x12 : sd.x 12 = s2.x 12 := by rw [xd 12 (by omega) (by omega) (by omega) (by omega)]; simp [sc, sa, upd]
    obtain ⟨s3, h3, b3, x1, x8, m3, xk⟩ := ex (CallProbe.wr sd 10 (UInt64.ofNat (ea (sd.x 0) 0)))
      (by simp [CallProbe.wr, bd, sc]) (by simp [CallProbe.wr, upd]; rw [xd 0 (by omega) (by omega) (by omega) (by omega)]; simp [sc, sa, upd, z0]) (by simp [CallProbe.wr, upd, x12])
      (by simp [CallProbe.wr]; rw [md _ (Or.inl rfl)])
      (by simp [CallProbe.wr]; rw [md _ (Or.inr (Or.inl rfl))])
    have s28 : SafeX KL C (S + 34, sd) := by
      simp only [SafeX]; simp [c28]; rw [xd 0 (by omega) (by omega) (by omega) (by omega)]; simp [sc, sa, upd, z0]
    refine ⟨s3, hX.trans (hY.trans (hD.trans (hd s28 a28 h3))), c31, b3, x1, x8, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [xk 2 (by omega) (by omega)]; simp [CallProbe.wr, upd]; rw [xd 2 (by omega) (by omega) (by omega) (by omega)]; simp [sc, sa, upd]
    · have x0 : sd.x 0 = 0 := by rw [xd 0 (by omega) (by omega) (by omega) (by omega)]; simp [sc, sa, upd, z0]
      rw [xk 10 (by omega) (by omega), ite_eq_right hN]; simp [CallProbe.wr, upd, ea, x0]
    · rw [xk 11 (by omega) (by omega)]; simp [CallProbe.wr, upd]; rw [xd 11 (by omega) (by omega) (by omega) (by omega)]; simp [sc, upd]
    · rw [m3]; simp only [CallProbe.wr, ite_eq_right (show (10 : Nat) ≠ 0 by omega)]
      have := byd i hi; rw [t14, t6] at this; exact this

/-- **the output does not fit**: the check in front of the copy loop leads to the stop with status −34 -/
theorem start_fullX {KL : LayW} {C : List J} {S w : Nat} (hS : At C S (startJ S w)) (s2 : St)
    (hlong : (s2.m ((s2.x 31).toNat + 8)).toNat < (s2.m (s2.m (s2.x 31).toNat).toNat).toNat)
    (hCl : S + 43 ≤ C.length) (hC18 : C.length < 2 ^ 18) (hw31 : wok KL (s2.x 31).toNat) (hwR : wok KL ((s2.x 31).toNat + 8)) (hwP : wok KL (s2.m (s2.x 31).toNat).toNat) :
    ∃ s3, SStarX KL C (S + 15, s2) (S + 38, s3) ∧ s3.m = s2.m ∧ s3.x 0 = s2.x 0 := by
  have a := fun j (hj : j < 43) => At.at hS j (by rw [startJ_len]; exact hj)
  have c0 : C[S + 15]? = some (.ld 5 31 0) := (a 15 (by omega)).trans rfl
  have c1 : C[S + 16]? = some (.ld 7 5 0) := (a 16 (by omega)).trans rfl
  have c2 : C[S + 17]? = some (.ld 30 31 8) := (a 17 (by omega)).trans rfl
  have c3 : C[S + 18]? = some (.bgeu 30 7 2) := (a 18 (by omega)).trans rfl
  have c4 : C[S + 19]? = some (.jal 0 19) := (a 19 (by omega)).trans rfl
  exact ⟨_, SStarX.ld c0 (s2.x 31).toNat (by simp) hw31 (by decide) (SStarX.ld c1 (s2.m (s2.x 31).toNat).toNat (by simp) hwP (by decide)
    (SStarX.ld c2 ((s2.x 31).toNat + 8) (by simp) hwR (by decide) (SStarX.bgeu (off := 2) c3 (by decide)
      (fun q => by exfalso; simp at q; omega) (fun _ => SStarX.jmp c4 (S + 38) (by omega) ⟨by omega, hC18⟩ (.refl _))))), by simp, by simp⟩

end Templates
