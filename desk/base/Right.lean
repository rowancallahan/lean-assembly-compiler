-- SPDX-License-Identifier: GPL-2.0-only
import Same
import Timer
/-! # The machine code of this base: at each wait the screen shows the picture of the state
Said of the abstract machine of ../../proofs/Machine.lean; `exec_ok` (code/Bytes.lean) says that the bytes do the same on Kraken's x86-64. -/
namespace Asm
open Code
variable {F : Firm} {P : Progs}
/-- what happened from wait `j` on, `n` events -/
def events (F : Firm) (j n : Nat) : List Desk.Event := (List.range' j n).map fun i => event (F.happens i)
theorem events_add (F : Firm) (j n : Nat) : events F 0 (j + n) = events F 0 j ++ events F j n := by unfold events; rw [← List.map_append, ← List.range'_append_1, Nat.zero_add]
/-- the picture after `n` events: line `Y`, as bytes for the screen. `x`: the files, behind what the firmware says of the screen -/
def pictureAfter (F : Firm) (x : List UInt8) (w : Nat) (n Y : Nat) : List UInt8 := Desk.seen x w F.high (Desk.after (Desk.filesOf x) w F.high Desk.first (events F 0 n)) Y
/-- **at each wait so far the screen was the picture**: each byte of each line; of wait number `n` it is the picture after the `n` events before it. `w`: how many pixels are in a line -/
def Pictures (F : Firm) (x : List UInt8) (w : Nat) : List Screen → Prop
  | [] => True
  | sc :: t => (∀ Y X, Y < F.high → X < 4 * w → sc (Y * (4 * F.step) + X) = (pictureAfter F x w t.length Y).getD X 0) ∧ Pictures F x w t
/-- where the machine comes to: it goes on, `n` waits are behind it, and all pictures were right; or STOP, but only if the firmware is not `Able` -/
def Comes' (F : Firm) (x : List UInt8) (w n : Nat) (W : World) : Prop := (W.code = behind loop ∧ (W.seen.length = n ∧ Pictures F x w W.seen)) ∨ (W.code = behind 215 ∧ ¬F.Able)
/-- the end does not hold at the start already: there the machine is at the first instruction, not behind a wait and not at STOP. So `Leads` cannot be true by `here` -/
theorem not_yet {F : Firm} {x : List UInt8} {w n : Nat} {c : Cpu} {s : Screen} : ¬ Comes' F x w n ⟨prog, c, s, []⟩ := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact absurd (congrArg List.length h) (show prog.length ≠ (behind loop).length by decide +kernel)
  · exact absurd (congrArg List.length h) (show prog.length ≠ (behind 215).length by decide +kernel)
theorem seen_len (x : List UInt8) (w h : Nat) (s : Desk.State) (l : Nat) : (Desk.seen x w h s l).length = 4 * w := Desk.drawn_len ..
/-- **as `Desk.Runs` goes, so goes the machine code** -/
theorem follows (A : F.Apart) (hS : Means P) {x : List UInt8} {w : Nat} (hw : 4 * w ≤ 4 * F.step) {M0 : Desk.Mach} {r0 : List UInt8}
    (all : ∀ m, ∃ M', Desk.Runs (4 * F.step) F.high M0 r0 (events F 0 m) M' ∧ ∀ l < F.high, M'.screen l = pictureAfter F x w m l) {n : Nat} {M : Desk.Mach} {r es M'} (R : Desk.Runs (4 * F.step) F.high M r es M') :
    ∀ {s p c sc t}, At F P s r p c → Twin F M s → Shows F s.drawn sc → Pictures F x w t → t.length + es.length = n → es = events F t.length es.length →
      (∀ es' M'', Desk.Runs (4 * F.step) F.high M r es' M'' → Desk.Runs (4 * F.step) F.high M0 r0 (events F 0 t.length ++ es') M'') → Leads F P (Pictures F x w) (Comes' F x w n) ⟨behind loop, c, sc, t⟩ := by
  have first : ∀ {c sc t}, Leads F P (Pictures F x w) (Comes' F x w n) ⟨turnCode, c.set 11 (UInt64.ofNat V), sc, t⟩ → Leads F P (Pictures F x w) (Comes' F x w n) ⟨behind loop, c, sc, t⟩ := fun h => by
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
    have now : Pictures F x w (sc :: t) := by
      refine ⟨fun Y X hY hX => ?_, g⟩
      obtain ⟨M1, R1, E1⟩ := all t.length
      have := link [] _ (.waits ob); rw [List.append_nil] at this; have := Desk.runs_once this R1; subst this
      have e := E1 Y hY; have l : (M.screen Y).length = 4 * w := by rw [e]; exact seen_len ..
      rw [← e]; exact D _ _ _ hY (by omega) (L.screen Y X hY (by omega))
    have e1 : e = event (F.happens t.length) ∧ es = events F (t.length + 1) es.length := by
      unfold events at ev; rw [List.length_cons, List.range'_succ, List.map_cons] at ev; exact ⟨(List.cons.inj ev).1, (List.cons.inj ev).2⟩
    refine first (round A T D (fun h => by rw [o] at h; cases h) (fun s' p' c' sc' h => by rw [o] at h; cases h) (fun r' p' c' h => by rw [o] at h; cases h) (fun h => ⟨⟨now, fun ne c v => ?_⟩, fun p' c' T' => ?_⟩))
    · exact dead A v fun c s => .inr ⟨rfl, fun a => ne a.1⟩
    · refine ih T' (by rw [e1.1]; exact hear_same L _) (by cases F.happens t.length <;> exact D) now (by rw [List.length_cons] at len ⊢; omega) (by rw [List.length_cons]; exact e1.2) fun es' M'' R' => ?_
      have := link (e :: es') M'' (.hears ob R')
      rw [List.length_cons, events_add F t.length 1, show events F t.length 1 = [e] by rw [e1.1]; rfl, List.append_assoc]; exact this
  | waits ob =>
    intro s p c sc t T L D g len ev link; exact .here (.inl ⟨rfl, by simpa using len, g⟩)

/-! ## From the first instruction on -/
/-- what the programs get to know: the screen, as the firmware says, and the files that lie in the image -/
def given (F : Firm) (files : List UInt8) : List UInt8 := List.replicate 64 0 ++ (Desk.le4 (F.w4 (F.info + 4)) ++ (Desk.le4 F.high ++ (Desk.le4 F.step ++ Desk.le4 (F.w4 (F.info + 12))))) ++ List.replicate 432 0 ++ files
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
/-- **from the first instruction of the base on, for any `n`: the machine comes to its `n`-th wait and behind it, and at each wait on the way every byte of the picture was on the screen; or it says STOP, and that only if the firmware is not `Able`.** Whatever keys and ticks come, and whatever GetTime says or that it fails.
`Setup`: what is wanted of the files and of the size of the screen, computed by desk/test/Table.lean. `ticks`: a time has 16 bytes -/
theorem machine_right (A : F.Apart) (hS : Means P) (ticks : ∀ k t, F.happens k = .tick (some t) → t.length = 16) {files c s} (small : files.length ≤ 1048576) (L : Handed F P files c)
    (S : Desk.Setup (given F files) (F.w4 (F.info + 4)) F.high) (wide : F.w4 (F.info + 4) ≤ F.step) (n : Nat) :
    Leads F P (Pictures F (given F files) (F.w4 (F.info + 4))) (Comes' F (given F files) (F.w4 (F.info + 4)) n) ⟨prog, c, s, []⟩ := by
  refine starts A small L (fun ne c v => dead A v fun c s => .inr ⟨rfl, ne⟩) fun w0 c B T => ?_
  have good : ∀ m, ∀ e ∈ events F 0 m, e.Ok := by
    intro m e h; obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; cases q : F.happens i with
    | key x => exact letter_small x
    | tick t => cases t with | none => exact List.length_replicate | some t => exact ticks i t q
  have r0 : Base.begin1 = Desk.record 3 2 384 0 := by decide
  have all := fun m => Desk.screen_is (given F files) _ _ (4 * F.step) S (Nat.mul_le_mul_left 4 wide) ⟨w0, fun _ => []⟩ B (events F 0 m) (good m)
  obtain ⟨M', R, _⟩ := all n
  refine follows A hS (Nat.mul_le_mul_left 4 wide) all R (by rw [← r0]; exact T) ⟨rfl, fun Y X _ h => by cases h⟩ (fun Y X b _ _ h => by simp [Base.lit] at h) trivial ?_ ?_ fun es' M'' R' => R'
  · unfold events; simp
  · unfold events; simp
/-! ## It can fail -/
/-- **a screen that stays as it is although a tick brought a new time is not what `Pictures` says**, if a pane shows the clock -/
theorem stale_is_wrong {x : List UInt8} {w : Nat} {sc : Screen} {l : List Screen} {t : List UInt8} (S : Desk.Setup x w F.high) (ht : t.length = 16) (hh : F.happens l.length = .tick (some t))
    (reads : (Desk.fontOf x (Desk.four x 512)).Reads) (s : Desk.State) (hs : s = Desk.after (Desk.filesOf x) w F.high Desk.first (events F 0 l.length)) (ok : s.Ok (Desk.filesOf x)) (new : Desk.showTime t ≠ Desk.showTime s.time)
    (i : Nat) (hi : i < (s.tree.rects ⟨0, 0, w, F.high⟩).length) (is : (Desk.filesOf x).kind (s.tree.panes.getD i Desk.list).what = 1)
    (room : 16 * Desk.at' x (Desk.four x 512) + 4 ≤ ((s.tree.rects ⟨0, 0, w, F.high⟩)[i]).w ∧ 3 * Desk.at' x (Desk.four x 512 + 1) + Desk.at' x 529 + 6 ≤ ((s.tree.rects ⟨0, 0, w, F.high⟩)[i]).h ∧ 0 < Desk.at' x (Desk.four x 512) ∧ 0 < Desk.at' x (Desk.four x 512 + 1)) : ¬ Pictures F x w (sc :: sc :: l) := by
  rintro ⟨a, b, _⟩
  have e : Desk.after (Desk.filesOf x) w F.high Desk.first (events F 0 (l.length + 1)) = { s with time := t } := by
    rw [events_add, hs, show events F l.length 1 = [.tick t] by unfold events; simp [hh, event]]; unfold Desk.after; rw [List.foldl_append]; rfl
  obtain ⟨Y, hY, ne⟩ := Desk.must_draw x w F.high S s ok t ht reads new i hi is room
  refine ne (Desk.same_list (by rw [seen_len, seen_len]) fun X hX => ?_)
  rw [seen_len] at hX
  have a := a Y X hY hX; have b := b Y X hY hX; unfold pictureAfter at a b; rw [List.length_cons, e] at a; rw [← hs] at b; rw [← b, ← a]
end Asm
