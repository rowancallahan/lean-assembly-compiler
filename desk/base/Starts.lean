-- SPDX-License-Identifier: GPL-2.0-only
import Claim
import Timer
/-! # From the first instruction to the head of the loop -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
theorem given_files (F : Firm) (files : List UInt8) (i : Nat) : (given F files).getD (512 + i) 0 = files.getD i 0 := by
  unfold given; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [Desk.le4]), ← List.getD_eq_getElem?_getD]; congr 1; simp [Desk.le4]
theorem given_info (F : Firm) (files : List UInt8) (i : Nat) (h : i < 16) : (given F files).getD (64 + i) 0 = (Desk.le4 (F.w4 (F.info + 4)) ++ (Desk.le4 F.high ++ (Desk.le4 F.step ++ Desk.le4 (F.w4 (F.info + 12))))).getD i 0 := by
  unfold given; rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [Desk.le4]; omega), ← List.getD_eq_getElem?_getD]; congr 1; simp
theorem booted {files m} (H : Full F P files m) : Desk.Booted (given F files) (fun i => m (Code.W + i)) := by
  have few := H.home.few
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact H.zero i (by simp only [Base.size]; omega) (.inl hi) (.inl (Nat.lt_trans hi (by decide)))
  · rw [given_info F files i hi]
    have e : Base.slice m (Code.W + Base.INFO) 16 = (Base.slice m (Code.W + Base.INFO) 24).take 16 := (Base.slice_take _ _ _ _ (by decide)).symm
    rw [H.screen] at e; have := congrArg (·.getD i 0) e; rw [Base.slice_get _ _ _ _ hi] at this
    show m (Code.W + (Base.INFO + i)) = _; rw [← Nat.add_assoc, this]; rfl
  · rw [given_files]; have l : i < files.length := by unfold given at hi; simp [Desk.le4] at hi; omega
    have := congrArg (·.getD i 0) H.font; rw [Base.slice_get _ _ _ _ l] at this
    show m (Code.W + (Base.FONT + i)) = _; rw [← Nat.add_assoc, this]
/-- **from the start to the head of the loop** -/
theorem starts {Good : List Screen → Prop} {Q : World → Prop} (A : F.Apart) {files c s} (small : files.length ≤ 1048576) (L : Handed F P files c) (st : ¬F.Able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, []⟩)
    (k : ∀ w0 c, Desk.Booted (given F files) w0 → At F P ⟨w0, []⟩ Base.begin1 REC c → Leads F P Good Q ⟨behind loop, c, s, []⟩) : Leads F P Good Q ⟨prog, c, s, []⟩ := by
  refine zeroed L fun c0 L => first_calls A L fun c1 K h8 => ?_
  refine list_devices A K h8 st fun c2 r2 R2 => ?_
  have all : ∀ n i, i + n = F.devs → ∀ c, c.reg 11 = UInt64.ofNat V → Rows F P files i c.mem → Leads F P Good Q ⟨behind 107, c, s, []⟩ := by
    intro n; induction n with
    | zero =>
      intro i e c r R; obtain rfl : i = F.devs := by omega
      have r' : c.reg 11 = 2200961024 := by rw [r]; decide
      have n1 := R.next; have n2 := R.count; nums at n1 n2
      rw [at_107]; apply does; unfold s107; walk [r', n1, n2]
      refine ⟨by decide +kernel, ask_screen A (by exact r) (by exact R) st fun c4 R4 y1 y2 => last_ok R4 st y1 y2 fun c5 H p e b => ?_⟩
      refine clock_ok A H small (fun ne => st fun a => ne a.1) fun c6 H6 home S => ?_
      exact k _ _ (booted H6) ⟨home, fun _ _ => rfl, by rw [S.ld _ (by decide)]; exact p, by rw [S.ld _ (by decide)]; exact e, Nat.le_refl _, by decide, (S.slice _ _ (by decide)).trans b⟩
    | succ n ih => intro i e c r R; exact one_device A r R (by omega) st fun c' r' R' => ih (i + 1) (by omega) c' r' R'
  exact all F.devs 0 (by omega) c2 r2 R2
end Asm
