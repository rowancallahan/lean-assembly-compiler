/- SCALAR_FREE (Testing/notes/SCALAR_FREE.md): the releasing wrapper's success contract.  `freeX`: from the inner node's
`EVHwS` (one word, at pc + 4) to the wrapper's (`pushA 1 pc 30`; inner; `restT`) for `freeS`.  The pushed heap top
lies just above the inner node's stack window, which keeps every cell at or above its t6; `restT` moves the result over
it and puts it back into t5. -/
import Nano.Run.EVSLeaf
import Nano.Run.Rel
namespace Templates
open CallProbe SimW SafeRun

/-- `restT`'s plain run -/
theorem rest_run {C : List J} {pc : Nat} (s : St) (hC : At C pc restT) (hlt : (s.x 31).toNat + 16 < 2 ^ 63) :
    run C 5 (pc, s) = some (pc + 5, ⟨upd (upd (upd (upd s.x 5 (s.m (s.x 31).toNat)) 6 (s.m ((s.x 31).toNat + 8))) 31
        (UInt64.ofNat ((s.x 31).toNat + 8))) 30 (s.m ((s.x 31).toNat + 8)),
      upd s.m ((s.x 31).toNat + 8) (s.m (s.x 31).toNat), s.b, s.ly⟩) := by
  have h0 := hC.at 0 (by simp [restT]); have h1 := hC.at 1 (by simp [restT]); have h2 := hC.at 2 (by simp [restT])
  have h3 := hC.at 3 (by simp [restT]); have h4 := hC.at 4 (by simp [restT])
  simp [restT] at h0 h1 h2 h3 h4
  have e0 : ea (s.x 31) 0 = (s.x 31).toNat := by simp [ea]
  have e8 : ea (s.x 31) 8 = (s.x 31).toNat + 8 := by simp [ea]; omega
  have t8 : (UInt64.ofNat ((s.x 31).toNat + 8)).toNat = (s.x 31).toNat + 8 := by simp [UInt64.toNat_ofNat]; omega
  have ev : ∀ u : UInt64, UInt64.ofNat (ea u 0) = u := by intro u; simp [ea]
  have e8' : ea (s.x 31 + 8) 0 = (s.x 31).toNat + 8 := by simp [ea, UInt64.toNat_add]; omega
  simp [run, step, h0, h1, h2, h3, h4, wr, e0, e8, e8', ev, upd_same, upd_other _ _ (show (5:Nat) ≠ 31 by decide),
    upd_other _ _ (show (6:Nat) ≠ 31 by decide), upd_other _ _ (show (6:Nat) ≠ 5 by decide),
    upd_other _ _ (show (31:Nat) ≠ 6 by decide), upd_other _ _ (show (31:Nat) ≠ 5 by decide),
    upd_other _ _ (show (30:Nat) ≠ 31 by decide), upd_other _ _ (show (31:Nat) ≠ 30 by decide),
    upd_other _ _ (show (30:Nat) ≠ 6 by decide), upd_other _ _ (show (5:Nat) ≠ 30 by decide),
    upd_other _ _ (show (5:Nat) ≠ 6 by decide)]

theorem int_lt (u : UInt64) : ((u.toNat : Int) + 0) < 2 ^ 64 := by have := u.toNat_lt; omega

/-- `restT`'s safe run -/
theorem rest_srun {K : LayW} {C : List J} {pc : Nat} (s : St) (hC : At C pc restT) (hlt : (s.x 31).toNat + 16 < 2 ^ 63)
    (w0 : wok K (s.x 31).toNat) (w8 : wok K ((s.x 31).toNat + 8)) :
    SStarX K C (pc, s) (pc + 5, ⟨upd (upd (upd (upd s.x 5 (s.m (s.x 31).toNat)) 6 (s.m ((s.x 31).toNat + 8))) 31
        (UInt64.ofNat ((s.x 31).toNat + 8))) 30 (s.m ((s.x 31).toNat + 8)),
      upd s.m ((s.x 31).toNat + 8) (s.m (s.x 31).toNat), s.b, s.ly⟩) := by
  refine sstar_of_run (rest_run s hC hlt) fun j hj c hc => ?_
  have h0 := hC.at 0 (by simp [restT]); have h1 := hC.at 1 (by simp [restT]); have h2 := hC.at 2 (by simp [restT])
  have h3 := hC.at 3 (by simp [restT]); have h4 := hC.at 4 (by simp [restT])
  simp [restT] at h0 h1 h2 h3 h4
  have e0 : ea (s.x 31) 0 = (s.x 31).toNat := by simp [ea]
  have e8 : ea (s.x 31) 8 = (s.x 31).toNat + 8 := by simp [ea]; omega
  have t8 : (UInt64.ofNat ((s.x 31).toNat + 8)).toNat = (s.x 31).toNat + 8 := by simp [UInt64.toNat_ofNat]; omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · simp [run] at hc; subst hc; simp [SafeX, h0, e0]; exact w0
  · simp [run, step, h0, wr] at hc; subst hc; simp [SafeX, h1, upd_other _ _ (show (31:Nat) ≠ 5 by decide), e8]; first | exact w8 | exact ⟨by omega, w8⟩
  · simp [run, step, h0, h1, wr] at hc; subst hc
    simp [SafeX, h2, upd_other _ _ (show (31:Nat) ≠ 5 by decide), upd_other _ _ (show (31:Nat) ≠ 6 by decide)]; omega
  · simp [run, step, h0, h1, h2, wr] at hc; subst hc
    simp only [SafeX, h3]
    exact ⟨by decide, by decide, by decide, by decide, by omega, int_lt _⟩
  · simp [run, step, h0, h1, h2, h3, wr] at hc; subst hc
    simp only [SafeX, h4]
    refine ⟨by decide, by decide, by decide, by decide, by omega, ?_⟩
    simp only [upd_same, upd_other _ _ (show (31:Nat) ≠ 30 by decide), upd_other _ _ (show (31:Nat) ≠ 6 by decide),
      upd_other _ _ (show (31:Nat) ≠ 5 by decide), e0, e8]
    simp only [ea, t8]; rw [show ((((s.x 31).toNat + 8 : Nat) : Int) + 0).toNat = (s.x 31).toNat + 8 by omega]; exact w8

/-- **the releasing wrapper, success**: push t5 at pc, the inner one-word node at pc + 4, `restT` after it -/
theorem freeX {KL : LayW} {C : List J} {pc len p nl hb E0 : Nat} {Inv : St → Prop} {R W : Nat → Prop} {S : SemW}
    (hI : InvOKH hb p Inv) (hP : At C pc (pushA 1 pc 30)) (hS : EVHwS KL C (pc + 4) len p nl Inv hb E0 R W 1 S)
    (hR : At C (pc + 4 + len) restT) :
    EVHwS KL C pc (4 + len + 5) p nl Inv hb E0 R W 1 (freeS S) where
  stable := fun env env' sp H h => by simp only [freeS]; rw [hS.stable env env' (sp - 8) H h]
  run := fun s env H vs H2 I0 z0 F0 O0 R0 L0 A0 hFS => by
    simp only [freeS] at hFS
    split at hFS
    rotate_left; · simp at hFS
    rename_i hc
    simp only [Option.map_eq_some_iff] at hFS
    obtain ⟨⟨vs1, H1⟩, hS1, e⟩ := hFS
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    have top0 : (s.x 30).toNat = H.top := R0.t5
    have sp16 : 24 ≤ (s.x 31).toNat := by have := R0.hbTop; have := R0.hb16; omega
    have sp_lt : (s.x 31).toNat + 8 * p + 16 < 2 ^ 62 := by have := O0.fit; have := O0.below; omega
    -- the push of t5
    have w8 := push_wok L0 O0 R0 hc
    have r1 := push_srun (K := KL) (C := C) (pc := pc) (s := s) (r := 30) (oom := (1 : Int) - ((pc : Int) + 2))
      (by simpa [pushA] using hP) (by decide) (by decide) (by decide) (by omega) w8
    generalize hs1 : (⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 8)), upd s.m ((s.x 31).toNat - 8) (s.x 30), s.b, s.ly⟩ : St) = s1 at r1
    have t1 : (s1.x 31).toNat = (s.x 31).toNat - 8 := by subst hs1; simp [upd_same, UInt64.toNat_ofNat]; omega
    have x1 : ∀ r, r ≠ 31 → s1.x r = s.x r := by intro r hr; subst hs1; simp [upd_other _ _ hr]
    have m1 : ∀ a, s1.m a = if a = (s.x 31).toNat - 8 then s.x 30 else s.m a := by
      intro a; subst hs1; rfl
    have b1 : s1.b = s.b := by subst hs1; rfl
    have ly1 : s1.ly = s.ly := by subst hs1; rfl
    have hne : ∀ k, k < nl → slotAddr p (s.x 8).toNat k ≠ (s.x 31).toNat - 8 := fun k hk => by
      have := slotAddr_ge (T := (s.x 31).toNat) (by have := O0.below; omega) O0.pnl hk; omega
    have I1 : Inv s1 := hI s s1 I0 (x1 8 (by decide)) (x1 28 (by decide)) (x1 29 (by decide)) b1 ly1 (fun a ha => by
      rw [m1, ite_eq_right]; intro e; apply ha; refine ⟨by have := R0.hbTop; omega, ?_⟩; have := O0.below; omega)
    have F1 : Frame p nl s1 env := fun k hk => by
      show s1.m (slotAddr p (s1.x 8).toNat k) = env k
      rw [x1 8 (by decide), m1, ite_eq_right (hne k hk)]; exact F0 k hk
    have O1 : FrameOK p nl s1 := ⟨by rw [t1, x1 8 (by decide)]; have := O0.below; omega, O0.pnl,
      by rw [x1 8 (by decide)]; exact O0.fit⟩
    have R1 : HRel hb s1 H := HRel_stack R0 (x1 30 (by decide)) (by rw [t1]; omega)
      (fun a _ h2 => by rw [m1, ite_eq_right (by omega)])
    have L1 : Lay KL hb E0 p s1 := L0.post (x1 8 (by decide)) b1 (w := 1) (by rw [t1]) (by have := R0.hbTop; have := R0.hb16; omega)
    have z1 : s1.x 0 = 0 := by rw [x1 0 (by decide)]; exact z0
    obtain ⟨s2, env2, r2, I2, z2, p2, l2, v2, e82, F2, ag2, R2, A2, m2⟩ :=
      hS.run s1 env H vs1 H1 I1 z1 F1 O1 R1 L1 A0 (by rw [t1]; exact hS1)
    -- the restore
    have t2 : (s2.x 31).toNat = (s.x 31).toNat - 16 := by rw [p2, t1]; omega
    have sv8 : s2.m ((s2.x 31).toNat + 8) = s.x 30 := by
      rw [t2, show (s.x 31).toNat - 16 + 8 = (s1.x 31).toNat by omega, m2 _ (Nat.le_refl _)
        (fun k hk _ => by rw [x1 8 (by decide), t1]; exact (hne k hk).symm), m1, t1, ite_eq_left rfl]
    have L2 : Lay KL hb E0 p s2 := L1.post e82 r2.star.b (w := 1) p2 (by rw [t1]; have := R1.hbTop; have := R0.hb16; omega)
    have w20 : wok KL (s2.x 31).toNat := L2.wok (by have := R2.hbTop; have := R2.topSp; omega)
      (by rw [t2]; have := L0.top; have := O0.below; omega) L2.a31
    have w28 : wok KL ((s2.x 31).toNat + 8) := L2.wok (by have := R2.hbTop; have := R2.topSp; omega)
      (by rw [t2]; have := L0.top; have := O0.below; omega) (by have := L2.a31; omega)
    have r3 := rest_srun (K := KL) s2 hR (by rw [t2]; omega) w20 w28
    rw [sv8] at r3
    generalize hs3 : (⟨upd (upd (upd (upd s2.x 5 (s2.m (s2.x 31).toNat)) 6 (s.x 30)) 31
        (UInt64.ofNat ((s2.x 31).toNat + 8))) 30 (s.x 30),
      upd s2.m ((s2.x 31).toNat + 8) (s2.m (s2.x 31).toNat), s2.b, s2.ly⟩ : St) = s3 at r3
    have t3 : (s3.x 31).toNat = (s.x 31).toNat - 8 := by
      subst hs3; simp [upd_same, upd_other _ _ (show (31:Nat) ≠ 30 by decide), UInt64.toNat_ofNat, t2]; omega
    have x3 : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 30 → r ≠ 31 → s3.x r = s2.x r := by
      intro r a b c d; subst hs3; simp [upd_other _ _ a, upd_other _ _ b, upd_other _ _ c, upd_other _ _ d]
    have x30 : s3.x 30 = s.x 30 := by subst hs3; simp [upd_same]
    have m3 : ∀ a, s3.m a = if a = (s.x 31).toNat - 8 then s2.m ((s.x 31).toNat - 16) else s2.m a := by
      intro a; subst hs3; simp only [upd, t2]; rw [show (s.x 31).toNat - 16 + 8 = (s.x 31).toNat - 8 by omega]
    have b3 : s3.b = s2.b := by subst hs3; rfl
    have ly3 : s3.ly = s2.ly := by subst hs3; rfl
    have hv1 : s2.m ((s.x 31).toNat - 16) = vs1.getD 0 0 := by
      have := v2 0 (by omega); rw [t1] at this; rw [← this]; congr 1; try omega
    have hne2 : ∀ k, k < nl → slotAddr p (s2.x 8).toNat k ≠ (s.x 31).toNat - 8 := fun k hk => by
      rw [e82, x1 8 (by decide)]; exact hne k hk
    have F3 : Frame p nl s3 env2 := fun k hk => by
      show s3.m (slotAddr p (s3.x 8).toNat k) = env2 k
      rw [x3 8 (by decide) (by decide) (by decide) (by decide), m3, ite_eq_right (hne2 k hk)]; exact F2 k hk
    refine ⟨s3, env2, ?_, ?_, ?_, by rw [t3], l2, ?_, ?_, F3, ag2, ?_, ?_, ?_⟩
    · exact (r1.trans r2).trans (by simpa [Nat.add_assoc] using r3)
    · exact hI s2 s3 I2 (x3 8 (by decide) (by decide) (by decide) (by decide)) (x3 28 (by decide) (by decide) (by decide) (by decide))
        (x3 29 (by decide) (by decide) (by decide) (by decide)) b3 ly3 (fun a ha => by
          rw [m3, ite_eq_right]; intro e; apply ha; rw [e82, x1 8 (by decide)]
          refine ⟨by have := R0.hbTop; omega, ?_⟩; have := O0.below; omega)
    · rw [x3 0 (by decide) (by decide) (by decide) (by decide)]; exact z2
    · intro i hi; have : i = 0 := by omega
      subst this; rw [m3, ite_eq_left (by omega), hv1]
    · rw [x3 8 (by decide) (by decide) (by decide) (by decide), e82, x1 8 (by decide)]
    · refine ⟨R0.hb16, R0.hbTop, by simp [relH]; omega, by simp [relH]; exact R0.top8, ?_, ?_⟩
      · rw [x30]; exact top0
      · intro a u ha1 ha2 hv
        simp only [relH] at ha2 hv
        split at hv
        · rename_i hlt
          rw [m3, ite_eq_right (by omega)]; exact R2.cells a u ha1 hlt hv
        · simp at hv
    · intro a u hv; simp only [relH] at hv; split at hv
      · exact A2 a u hv
      · simp at hv
    · intro a ha hW
      rw [m3, ite_eq_right (by omega)]
      rw [m2 a (by rw [t1]; omega) (fun k hk hk' => by rw [x1 8 (by decide)]; exact hW k hk hk'), m1, ite_eq_right (by omega)]

end Templates
