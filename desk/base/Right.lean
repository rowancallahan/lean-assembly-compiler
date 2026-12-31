-- SPDX-License-Identifier: GPL-2.0-only
import Starts
/-! # The claim is true of this base -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
/-- **as `Desk.Runs` goes, so goes the machine code** -/
theorem follows (A : F.Apart) (hS : Means P) {x : List UInt8} {w : Nat} (hw : 4 * w ≤ 4 * F.step) {M0 : Desk.Mach} {r0 : List UInt8}
    (all : ∀ m, ∃ M', Desk.Runs (4 * F.step) F.high M0 r0 (events made F 0 m) M' ∧ ∀ l < F.high, M'.screen l = pictureAfter made F x w m l) {n : Nat} {M : Desk.Mach} {r es M'} (R : Desk.Runs (4 * F.step) F.high M r es M') :
    ∀ {s p c sc t}, At F P s r p c → Twin F M s → Shows F s.drawn sc → Pictures made F x w t → t.length + es.length = n → es = events made F t.length es.length →
      (∀ es' M'', Desk.Runs (4 * F.step) F.high M r es' M'' → Desk.Runs (4 * F.step) F.high M0 r0 (events made F 0 t.length ++ es') M'') → Leads F P (Pictures made F x w) (Comes' made F x w n) ⟨behind loop, c, sc, t⟩ := by
  have first : ∀ {c sc t}, Leads F P (Pictures made F x w) (Comes' made F x w n) ⟨turnCode, c.set 11 (UInt64.ofNat V), sc, t⟩ → Leads F P (Pictures made F x w) (Comes' made F x w n) ⟨behind loop, c, sc, t⟩ := fun h => by
    rw [loop_first]; exact .through (l := [.num 11 V]) rfl h
  induction R with
  | @go M M1 M' r es ob R ih =>
    intro s p c sc t T L D g len ev link; have o := obey_same (P := P) hS L (List.take 16 r); rw [ob] at o; obtain ⟨s1, o, L1⟩ := o
    refine first (round A T D (fun h => by rw [o] at h; cases h) (fun s' p' c' sc' h T' D' => ?_) (fun r' p' c' h => by rw [o] at h; cases h) (fun h => by rw [o] at h; cases h))
    rw [o] at h; cases h; exact ih T' L1 D' g len ev fun es' M'' R' => link es' M'' (.go ob R')
  | @again M M1 M' r r1 es ob R ih =>
    intro s p c sc t T L D g len ev link; have o := obey_same (P := P) hS L (List.take 16 r); rw [ob] at o; obtain ⟨e, o⟩ := o; subst e
    refine first (round A T D (fun h => by rw [o] at h; cases h) (fun s' p' c' sc' h => by rw [o] at h; cases h) (fun r' p' c' h T' => ?_) (fun h => by rw [o] at h; cases h))
    rw [o] at h; cases h; exact ih T' L D g len ev fun es' M'' R' => link es' M'' (.again ob R')
  | @hears M M' r e es ob R ih =>
    intro s p c sc t T L D g len ev link; have o := obey_same (P := P) hS L (List.take 16 r); rw [ob] at o
    have now : Pictures made F x w (sc :: t) := by
      refine ⟨fun Y X hY hX => ?_, g⟩
      obtain ⟨M1, R1, E1⟩ := all t.length
      have := link [] _ (.waits ob); rw [List.append_nil] at this; have := Desk.runs_once this R1; subst this
      have e := E1 Y hY; have l : (M.screen Y).length = 4 * w := by rw [e]; exact seen_len ..
      rw [← e]; exact D _ _ _ hY (by omega) (L.screen Y X hY (by omega))
    have e1 : e = made (F.happens t.length) ∧ es = events made F (t.length + 1) es.length := by
      unfold events at ev; rw [List.length_cons, List.range'_succ, List.map_cons] at ev; exact ⟨(List.cons.inj ev).1, (List.cons.inj ev).2⟩
    refine first (round A T D (fun h => by rw [o] at h; cases h) (fun s' p' c' sc' h => by rw [o] at h; cases h) (fun r' p' c' h => by rw [o] at h; cases h) (fun h => ⟨⟨now, fun ne c v => ?_⟩, fun p' c' T' => ?_⟩))
    · exact dead A v fun c s => .inr ⟨rfl, fun a => ne a.1⟩
    · refine ih T' (by rw [e1.1]; exact hear_same L _) (by cases F.happens t.length <;> exact D) now (by rw [List.length_cons] at len ⊢; omega) (by rw [List.length_cons]; exact e1.2) fun es' M'' R' => ?_
      have := link (e :: es') M'' (.hears ob R')
      rw [List.length_cons, events_add made F t.length 1, show events made F t.length 1 = [e] by rw [e1.1]; rfl, List.append_assoc]; exact this
  | waits ob =>
    intro s p c sc t T L D g len ev link; exact .here (.inl ⟨rfl, by simpa using len, g⟩)

/-! ## From the first instruction on -/
/-- what this base does, with `made` for `event` -/
theorem machine_does {files c s} (E : Env F P files c) (n : Nat) : Leads F P (Pictures made F (given F files) (F.w4 (F.info + 4))) (Comes' made F (given F files) (F.w4 (F.info + 4)) n) ⟨prog, c, s, []⟩ := by
  obtain ⟨A, hS, ticks, small, L, S, wide⟩ := E
  refine starts A small L (fun ne c v => dead A v fun c s => .inr ⟨rfl, ne⟩) fun w0 c B T => ?_
  have good : ∀ m, ∀ e ∈ events made F 0 m, e.Ok := by
    intro m e h; obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact made_ok _ (ticks i)
  have r0 : Base.begin1 = Desk.record 3 2 384 0 := by decide
  have all := fun m => Desk.screen_is (given F files) _ _ (4 * F.step) S (Nat.mul_le_mul_left 4 wide) ⟨w0, fun _ => []⟩ B (events made F 0 m) (good m)
  obtain ⟨M', R, _⟩ := all n
  refine follows A hS (Nat.mul_le_mul_left 4 wide) all R (by rw [← r0]; exact T) ⟨rfl, fun Y X _ h => by cases h⟩ (fun Y X b _ _ h => by simp [Base.lit] at h) trivial ?_ ?_ fun es' M'' R' => R'
  · unfold events; simp
  · unfold events; simp
/-- **the claim is true of our base.** For two bases with a mistake it is false: base/bad -/
theorem machine_right : Claim prog := fun _ _ _ _ _ n E => machine_does E n
end Asm
