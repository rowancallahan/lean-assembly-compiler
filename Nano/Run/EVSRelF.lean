/- SCALAR_FREE (Testing/notes/SCALAR_FREE.md): the releasing wrapper's failure contract `freeCap` (see EVSRel.lean for
the success side). -/
import Nano.Run.EVSRel
import Nano.Run.RoomRun
namespace Templates
open CallProbe SimW SafeRun

/-- **the releasing wrapper, failure**: no room for the push of t5 is `room` at the OOM stub (word 1); a failure of the
inner node is the inner node's -/
theorem freeCap {KL : LayW} {fk : Fail} {tg : Nat} {C : List J} {pc p nl hb E0 : Nat} {Inv G : St → Prop}
    {R : Nat → Prop} {S : SemWX}
    (hI : InvOKH hb p Inv) (hG : ∀ s, Inv s → G s) (hP : At C pc (pushA 1 pc 30))
    (cS : CapW fk tg KL C (pc + 4) p nl Inv G hb E0 R S) (t1 : fk = .room → tg = 1) (h1 : 1 < C.length)
    (hC18 : C.length < 2 ^ 18) (hl : pc + 3 < C.length) :
    CapW fk tg KL C pc p nl Inv G hb E0 R (freeF S) where
  stable := fun env env' sp H h => by simp only [freeF]; rw [cS.stable env env' (sp - 8) H h]
  cap := fun s env H I0 z0 F0 O0 R0 L0 A0 hFS => by
    simp only [freeF] at hFS
    have top0 : (s.x 30).toNat = H.top := R0.t5
    split at hFS
    · rename_i hc
      have sp16 : 24 ≤ (s.x 31).toNat := by have := R0.hbTop; have := R0.hb16; omega
      have lt64 := (s.x 31).toNat_lt
      have w8 := push_wok L0 O0 R0 hc
      have r1 := push_srun (K := KL) (C := C) (pc := pc) (s := s) (r := 30) (oom := (1 : Int) - ((pc : Int) + 2))
        (by simpa [pushA] using hP) (by decide) (by decide) (by decide) (by omega) w8
      generalize hs1 : (⟨upd s.x 31 (UInt64.ofNat ((s.x 31).toNat - 8)), upd s.m ((s.x 31).toNat - 8) (s.x 30), s.b, s.ly⟩ : St) = s1 at r1
      have t1' : (s1.x 31).toNat = (s.x 31).toNat - 8 := by subst hs1; simp [upd_same, UInt64.toNat_ofNat]; omega
      have x1 : ∀ r, r ≠ 31 → s1.x r = s.x r := by intro r hr; subst hs1; simp [upd_other _ _ hr]
      have m1 : ∀ a, s1.m a = if a = (s.x 31).toNat - 8 then s.x 30 else s.m a := by intro a; subst hs1; rfl
      have b1 : s1.b = s.b := by subst hs1; rfl
      have ly1 : s1.ly = s.ly := by subst hs1; rfl
      have hne : ∀ k, k < nl → slotAddr p (s.x 8).toNat k ≠ (s.x 31).toNat - 8 := fun k hk => by
        have := slotAddr_ge (T := (s.x 31).toNat) (by have := O0.below; omega) O0.pnl hk; omega
      have I1 : Inv s1 := hI s s1 I0 (x1 8 (by decide)) (x1 28 (by decide)) (x1 29 (by decide)) b1 ly1 (fun a ha => by
        rw [m1, ite_eq_right]; intro e; apply ha; refine ⟨by have := R0.hbTop; omega, ?_⟩; have := O0.below; omega)
      have F1 : Frame p nl s1 env := fun k hk => by
        show s1.m (slotAddr p (s1.x 8).toNat k) = env k
        rw [x1 8 (by decide), m1, ite_eq_right (hne k hk)]; exact F0 k hk
      have O1 : FrameOK p nl s1 := ⟨by rw [t1', x1 8 (by decide)]; have := O0.below; omega, O0.pnl,
        by rw [x1 8 (by decide)]; exact O0.fit⟩
      have R1 : HRel hb s1 H := HRel_stack R0 (x1 30 (by decide)) (by rw [t1']; omega)
        (fun a _ h2 => by rw [m1, ite_eq_right (by omega)])
      have L1 : Lay KL hb E0 p s1 := L0.post (x1 8 (by decide)) b1 (w := 1) (by rw [t1']) (by omega)
      have z1 : s1.x 0 = 0 := by rw [x1 0 (by decide)]; exact z0
      have hS1 : S env (s1.x 31).toNat H = .error fk := by
        rw [t1']; revert hFS; cases S env ((s.x 31).toNat - 8) H <;> simp [Except.map]
      obtain ⟨s', r', g', z'⟩ := cS.cap s1 env H I1 z1 F1 O1 R1 L1 A0 hS1
      exact ⟨s', r1.trans r', g', z'⟩
    · rename_i hc
      cases hFS
      rw [t1 rfl]
      have r := push_oom_srun (K := KL) (s := s) (by simpa [pushA] using hP) (hrel_sp R0) (by omega) h1 hC18 hl
      refine ⟨_, r, hG _ (hI s _ I0 ?_ ?_ ?_ rfl rfl (fun a _ => rfl)), by simp [upd, z0]⟩ <;> simp [upd]

end Templates
