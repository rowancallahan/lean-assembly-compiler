-- SPDX-License-Identifier: GPL-2.0-only
import Witness
import Whole
/-! # `screen_is` and `obey_same` can fail, too
`screen_is` stands on `Desk.Runs`: from records to waits. Here what a base puts in is a parameter: the first record, what it writes down of an event, and what it does for a record -/
namespace Asm
open Desk (Mach Event record)
/-- `Desk.Runs` with `hear` for `Desk.hear` -/
inductive RunsBy (hear : Mach → Event → Mach) (wide high : Nat) : Mach → List UInt8 → List Event → Mach → Prop where
  | go {M M1 M' r es} : Desk.obey wide high M (r.take 16) = .go M1 → RunsBy hear wide high M1 (r.drop 16) es M' → RunsBy hear wide high M r es M'
  | again {M M1 M' r r1 es} : Desk.obey wide high M (r.take 16) = .again M1 r1 → RunsBy hear wide high M1 r1 es M' → RunsBy hear wide high M r es M'
  | hears {M M' r e es} : Desk.obey wide high M (r.take 16) = .wait → RunsBy hear wide high (hear M e) (r.drop 16) es M' → RunsBy hear wide high M r (e :: es) M'
  | waits {M r} : Desk.obey wide high M (r.take 16) = .wait → RunsBy hear wide high M r [] M
/-- what `screen_is` says, of a base with the first record `r` and with `hear` -/
def ScreenClaim (hear : Mach → Event → Mach) (r : List UInt8) : Prop := ∀ (x : List UInt8) (w h wide : Nat), Desk.Setup x w h → 4 * w ≤ wide → ∀ M : Mach, Desk.Booted x M.mem → ∀ es : List Event, (∀ e ∈ es, e.Ok) →
  ∃ M', RunsBy hear wide h M r es M' ∧ ∀ l < h, M'.screen l = Desk.seen x w h (Desk.after (Desk.filesOf x) w h Desk.first es) l
theorem runs_by {wide high M r es M'} (R : Desk.Runs wide high M r es M') : RunsBy Desk.hear wide high M r es M' := by
  induction R with
  | go h _ ih => exact .go h ih
  | again h _ ih => exact .again h ih
  | hears h _ ih => exact .hears h ih
  | waits h => exact .waits h
theorem screen_right : ScreenClaim Desk.hear (record 3 2 384 0) := fun x w h wide S hw M B es ok => by
  obtain ⟨M', R, e⟩ := Desk.screen_is x w h wide S hw M B es ok; exact ⟨M', runs_by R, e⟩
/-- the memory of the example -/
def M0 : Mach := ⟨fun i => if 19922944 ≤ i ∧ i < 19922960 then (given F0 files0).getD (64 + (i - 19922944)) 0 else if 20185088 ≤ i then (given F0 files0).getD (512 + (i - 20185088)) 0 else 0, fun _ => []⟩
theorem booted0 : Desk.Booted (given F0 files0) M0.mem := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => ?_⟩ <;> show (if _ then _ else _) = _
  · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem setup0 : Desk.Setup (given F0 files0) 80 80 := Desk.setup_is _ _ _ (by decide +kernel)
/-- **a base that waits first is noticed at the first wait** -/
theorem screen_first : ¬ ScreenClaim Desk.hear (record 5 0 0 0) := fun q => by
  obtain ⟨M', R, e⟩ := q _ 80 80 320 setup0 (by decide) M0 booted0 [] (fun _ h => by cases h)
  have ob : Desk.obey 320 80 M0 ((record 5 0 0 0).take 16) = .wait := by
    unfold Desk.obey; dsimp only; rw [show Desk.four ((record 5 0 0 0).take 16) 12 = 5 by decide, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have : M' = M0 := by cases R with | go k _ => rw [ob] at k; cases k | again k _ => rw [ob] at k; cases k | waits _ => rfl
  subst this; have := congrArg List.length (e 0 (by decide)); rw [seen_len] at this; cases this
/-- after a tick it writes down a key 0 -/
def forgets (M : Mach) : Event → Mach | .key k => Desk.hear M (.key k) | .tick _ => Desk.hear M (.key 0)
def without : Event → Event | .key k => .key k | .tick _ => .key 0
theorem runs_without {wide high M r es M'} (R : RunsBy forgets wide high M r es M') : Desk.Runs wide high M r (es.map without) M' := by
  induction R with
  | go h _ ih => exact .go h ih
  | again h _ ih => exact .again h ih
  | @hears _ _ _ e _ h _ ih => refine .hears h ?_; cases e <;> exact ih
  | waits h => exact .waits h
theorem kind0 : (Desk.filesOf (given F0 files0)).kind 1 = 1 := by decide +kernel
theorem key_nothing : Desk.after (Desk.filesOf (given F0 files0)) 80 80 Desk.first [.key 0] = Desk.first := by
  show Desk.next (Desk.filesOf (given F0 files0)) 80 80 Desk.first (.key 0) = _
  simp [Desk.next, Desk.first, Desk.Pane.key, Desk.Tree.change, Desk.Tree.count, Desk.Tree.panes, kind0]
/-- the picture after the first tick differs from the one before it -/
theorem tick_shows : ∃ Y < 80, Desk.seen (given F0 files0) 80 80 { Desk.first with time := T0 } Y ≠ Desk.seen (given F0 files0) 80 80 Desk.first Y :=
  Desk.must_draw _ 80 80 setup0 Desk.first ⟨rfl, by decide, by decide, by decide +kernel⟩ T0 rfl (Desk.reads_is _ _ (by decide +kernel)) (by decide) 0 (by decide) kind0
    (by rw [show (Desk.first.tree.rects ⟨0, 0, 80, 80⟩)[0]'(by decide) = ⟨0, 0, 40, 80⟩ from rfl]; decide +kernel)
/-- **a base that forgets the time is noticed at the second wait**; at the first one its picture is right -/
theorem screen_late : ¬ ScreenClaim forgets (record 3 2 384 0) := fun q => by
  obtain ⟨M', R, e⟩ := q _ 80 80 320 setup0 (by decide) M0 booted0 [.tick T0] (fun x h => by cases List.mem_singleton.1 h; rfl)
  obtain ⟨M2, R2, e2⟩ := Desk.screen_is _ 80 80 320 setup0 (by decide) M0 booted0 [.key 0] (fun x h => by cases List.mem_singleton.1 h; exact (by decide : (0 : Nat) < 65536))
  cases Desk.runs_once (runs_without R) R2
  obtain ⟨Y, hY, ne⟩ := tick_shows
  have a := e Y hY; have b := e2 Y hY; rw [key_nothing] at b; exact ne (a.symm.trans b)
/-- what `obey_same` says, of a base that does `ob` for a record -/
def ObeyClaim (ob : Base.Outside → Base.State → List UInt8 → Base.Next) : Prop := ∀ (F : Firm) (P : Progs) (M : Mach) (s : Base.State), Means P → Twin F M s → ∀ r : List UInt8, match Desk.obey (4 * F.step) F.high M r with
    | .go M1 => ∃ s1, ob (outside F P) s r = .go s1 ∧ Twin F M1 s1
    | .again M1 r1 => M1 = M ∧ ob (outside F P) s r = .again s r1
    | .wait => ob (outside F P) s r = .key s
    | .stop => True
theorem obey_right : ObeyClaim Base.obey := fun _ _ _ _ hS L r => obey_same hS L r
/-- **a base that does not draw is noticed** -/
theorem obey_wrong : ¬ ObeyClaim fun O s r => if Base.nat4 r 12 % 256 = 6 then .go s else Base.obey O s r := fun q => by
  have T : Twin F0 ⟨fun _ => 0, fun _ => []⟩ ⟨fun _ => 0, []⟩ := ⟨rfl, fun Y X _ h => by cases h⟩
  have := q F0 P0 _ _ env0.means T (record (6 + 256 * 4) 0 0 1)
  have hi : F0.high = 80 := by decide +kernel
  have st : F0.step = 80 := by decide +kernel
  rw [hi, st] at this
  have ob : Desk.obey (4 * 80) 80 ⟨fun _ => 0, fun _ => []⟩ (record (6 + 256 * 4) 0 0 1) = .go ⟨fun _ => 0, fun l => if 0 ≤ l ∧ l < 0 + 1 then Desk.look (fun _ => 0) (0 + (l - 0) * 4) 4 else []⟩ := by
    unfold Desk.obey; dsimp only
    rw [show Desk.four (record (6 + 256 * 4) 0 0 1) 12 = 1030 by decide, show Desk.four (record (6 + 256 * 4) 0 0 1) 0 = 0 by decide, show Desk.four (record (6 + 256 * 4) 0 0 1) 4 = 0 by decide, show Desk.four (record (6 + 256 * 4) 0 0 1) 8 = 1 by decide]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  rw [ob] at this; obtain ⟨s1, e, t⟩ := this
  dsimp only at e; rw [if_pos (by decide)] at e; cases e
  have := t.screen 0 0 (by rw [hi]; decide) (by decide); cases this
end Asm
