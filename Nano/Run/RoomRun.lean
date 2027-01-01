/- Opus box E: the out-of-memory exit (`room`) as SAFE runs: at the start of a def, and at the one push that asks, in
the routine that takes a block.  The jump goes to the OOM stub (word 1).  The other pushes do not ask: Nano/Run/Open.lean. -/
import Nano.Run.CapRun
import Nano.Run.EVSLeaf
namespace Templates
open CallProbe SimW SafeRun

theorem pushR_oom_srun {K : LayW} {C : List J} {pc tgt : Nat} {r : Nat} {s : St}
    (hC : At C pc (pushR tgt pc r)) (h16 : 16 ≤ (s.x 31).toNat)
    (hh : (s.x 31).toNat < (s.x 30).toNat + 8) (ht : tgt < C.length) (hC18 : C.length < 2 ^ 18)
    (hpc : pc + 3 < C.length) :
    SStarX K C (pc, s) (tgt, ⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 8)), s.m, s.b, s.ly⟩) := by
  refine sstar_of_run (pushR_oom (s := s) hC (by omega) hh) ?_
  intro j hj c hc
  have h0 := hC.at 0 (by simp [pushR]); have h1 := hC.at 1 (by simp [pushR]); have h2 := hC.at 2 (by simp [pushR])
  simp only [pushR, Nat.add_zero] at h0 h1 h2
  simp at h0 h1 h2
  have lt : (s.x 31).toNat < 2 ^ 64 := (s.x 31).toNat_lt
  have e : ea (s.x 31) (-8) = (s.x 31).toNat - 8 := by simp [ea]; omega
  have t6' : (UInt64.ofNat ((s.x 31).toNat - 8)).toNat = (s.x 31).toNat - 8 := by simp; omega
  have c2 : ¬ (s.x 30).toNat ≤ (s.x 31).toNat - 8 := by omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp [CallProbe.run] at hc; subst hc; simp [SafeX, h0]; omega
  · simp [CallProbe.run, CallProbe.step, h0] at hc; subst hc; simp [SafeX, h1]
  · simp [CallProbe.run, CallProbe.step, h0, h1, CallProbe.wr, e, upd_same, upd_other _ _ (show (30:Nat) ≠ 31 by decide), t6', c2] at hc
    subst hc
    simp [SafeX, h2]; omega

theorem run_add' {C : List J} {k l : Nat} {a b c : Nat × St} (h1 : CallProbe.run C k a = some b)
    (h2 : CallProbe.run C l b = some c) : CallProbe.run C (k + l) a = some c := by rw [run_add h1]; exact h2

/-- the def prologue at the OOM exit: no room for ra, s0, the locals and 2,000 bytes more; nothing is stored -/
theorem pro_oom_srun {K : LayW} {C : List J} {f r tgt : Nat} {s : St} (hC : At C f (proA tgt f r))
    (hr : r < 251) (hlo : 16 + 8 * r ≤ (s.x 31).toNat) (h30 : (s.x 30).toNat < 2 ^ 63)
    (hroom : (s.x 31).toNat < (s.x 30).toNat + 2016 + 8 * r)
    (ht : tgt < C.length) (hC18 : C.length < 2 ^ 18) (hl : f + 7 ≤ C.length) :
    ∃ s', SStarX K C (f, s) (tgt, s') ∧ s'.x 0 = s.x 0 ∧ s'.x 28 = s.x 28 ∧ s'.x 29 = s.x 29 ∧ s'.b = s.b ∧ s'.m = s.m := by
  obtain ⟨h0, h0', h1, h2, -⟩ := proA_at hC
  have e31 := proS_31 s r
  have lt := (s.x 31).toNat_lt
  have hn : ¬ ((proS s r).x 5).toNat ≤ ((proS s r).x 31).toNat := by rw [e31, proS_5 s r h30]; omega
  have a1 : CallProbe.step C (f + 2, proS s r) = some (f + 3, proS s r) := by
    simp only [CallProbe.step, h1, hn, ite_false]
  have a2 : CallProbe.step C (f + 3, proS s r) = some (tgt, proS s r) := by
    simp [CallProbe.step, h2, CallProbe.wr]; omega
  refine ⟨proS s r, .head ?_ (pro_s0 hC hlo) (.head ?_ (pro_s5 hC) (.head ?_ a1 (.head ?_ a2 (.refl _)))),
    proS_x s r (by decide) (by decide), proS_x s r (by decide) (by decide), proS_x s r (by decide) (by decide), rfl, rfl⟩
  · simp only [SafeX, h0]; omega
  · simp only [SafeX, h0', proS0_30]; omega
  · simp only [SafeX, h1]; decide
  · simp only [SafeX, h2]; omega

/-- **a def at any failure kind**: cap/stuck from the body as `defCap`; `room` also at the prologue's frame check -/
theorem defCapK {KL : LayW} {fk : Fail} {tg : Nat} {C : List J} {f p nl hb E0 : Nat} {IG : St → Prop} {Rb : Nat → Prop}
    {Sb : SemWX} (hIG : IGOK hb E0 IG) (hP : At C f (proA 1 f (nl - p)))
    (hB : CapW fk tg KL C (f + 7) p nl (IGp IG E0 p) IG hb E0 Rb Sb)
    (t1 : fk = .room → tg = 1) (hb2k : 2048 ≤ hb) (h1 : 1 < C.length) (hC18 : C.length < 2 ^ 18)
    (hfl : f + 7 ≤ C.length)
    (hpn : p ≤ nl) (hR : ∀ k, Rb k → k < p) (hnl : nl < 251) :
    CapD fk tg KL C f p IG hb E0 (defSF p nl Sb) := by
  by_cases hkr : fk = .room
  rotate_left
  · exact defCap hIG hP hB hkr hpn hR hnl
  subst hkr
  have t := t1 rfl
  subst t
  exact {
    cap := fun s args H ret I0 z0 R0 hl ha hE0 hE62 hx1 hret hlo hhi hbase ha31 A0 hS => by
      unfold defSF at hS
      split at hS
      rotate_left
      · rename_i hc
        have lt64 := (s.x 31).toNat_lt
        have top0 : (s.x 30).toNat = H.top := R0.2.2.2.2.1
        have hbt : hb ≤ H.top := R0.2.1
        have h30 : (s.x 30).toNat ≤ (s.x 31).toNat := by have := R0.2.2.1; omega
        have wk : ∀ a, hb ≤ a → a + 8 ≤ E0 → a % 8 = 0 → wok KL a := fun a h1 h2 h3 => ⟨by omega, by omega, h3⟩
        obtain ⟨s', r, e0, e28, e29, eb, hm⟩ := pro_oom_srun (K := KL) (s := s) hP (by omega) (by omega) (by omega) (by omega) h1 hC18 hfl
        exact ⟨s', r, hIG s s' I0 e28 e29 eb r.star.w (fun a _ => by rw [hm]), by rw [e0, z0], nofun⟩
      rename_i hc
      have lt64 := (s.x 31).toNat_lt
      have top0 : (s.x 30).toNat = H.top := R0.2.2.2.2.1
      have hbt : hb ≤ H.top := R0.2.1
      have wk : ∀ a, hb ≤ a → a + 8 ≤ E0 → a % 8 = 0 → wok KL a := fun a h1 h2 h3 => ⟨by omega, by omega, h3⟩
      obtain ⟨s1, hr1, h31, h8, hx, hm1⟩ := pro_srun (K := KL) (s := s) hP (by omega) (by rw [top0]; omega) (by omega)
        (wk _ (by omega) (by omega) (by omega)) (wk _ (by omega) (by omega) (by omega))
      -- the frame
      let env1 : Env := fun k => s1.m (slotAddr p ((s.x 31).toNat - 16) k)
      have F1 : Frame p nl s1 env1 := by intro k hk; show s1.m (slotAddr p (s1.x 8).toNat k) = _; rw [h8]
      have O1 : FrameOK p nl s1 := ⟨by rw [h31, h8]; omega, hpn, by rw [h8]; omega⟩
      have m1 : ∀ a, a ≠ (s.x 31).toNat - 8 → a ≠ (s.x 31).toNat - 16 → s1.m a = s.m a := by
        intro a h1 h2; rw [hm1, upd_other _ _ h2, upd_other _ _ h1]
      have b1 : s1.b = s.b := hr1.star.b
      have I1 : IGp IG E0 p s1 := by
        refine ⟨hIG s s1 I0 (hx 28 (by decide) (by decide) (by decide)) (hx 29 (by decide) (by decide) (by decide)) b1 hr1.star.w (fun a ha => ?_), ?_⟩
        · apply m1 <;> intro e <;> apply ha <;> have := R0.2.1 <;> omega
        · rw [h8]; omega
      have z1 : s1.x 0 = 0 := by rw [hx 0 (by decide) (by decide) (by decide), z0]
      have R1 : HRel hb s1 H := HRel_stack R0 (hx 30 (by decide) (by decide) (by decide)) (by rw [h31]; omega)
        (fun a _ h2 => m1 a (by omega) (by omega))
      have L1 : Lay KL hb E0 p s1 :=
        ⟨hlo, hhi, by rw [b1, hbase], by rw [h8]; omega, by rw [h31]; omega, by rw [h8]; omega⟩
      have hS1 : Sb env1 (s1.x 31).toNat H = .error .room := by
        rw [h31, ← hS]; apply hB.stable; intro k hk
        have hkp := hR k hk
        simp only [env1, argEnv, hkp, ite_true]
        rw [slotAddr_param hkp, m1 _ (by omega) (by omega), ← ha k hkp]; congr 1; omega
      obtain ⟨s2, r2, I2, z2⟩ := hB.cap s1 env1 H I1 z1 F1 O1 R1 L1 A0 hS1
      exact ⟨s2, (hr1).trans r2, I2, z2⟩
  }

end Templates
