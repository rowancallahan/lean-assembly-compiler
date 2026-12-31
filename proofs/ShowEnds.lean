-- SPDX-License-Identifier: GPL-2.0-only
import ShowAll
import CallOnce
/-! # nano/next/step.lean: how it begins, and that its theorem has teeth -/
namespace Show
open Script (le4 eventB)
open Step (Typed)
open Brain (answer tell who nxt ce cp l4 w4 bODY rAW rES pAP sTA)
/-! ## The start -/
/-- the state at the start: columns and rows, and nothing but zeros -/
def first0 (c r : UInt8) : Text := c :: r :: List.replicate (23 + r.toNat * (2 * c.toNat + 4)) 0
/-- **the first picture**: from there, with an event that says that nothing was stopped, the program waits for a key, and the rows are those of the empty session -/
theorem begins {s : Screen} {c r : UInt8} (hc : s.cols = c.toNat) (hr : s.rows = r.toNat) (c0 : 45 ≤ c.toNat) (c1 : c.toNat ≤ 253) (r0 : 6 ≤ r.toNat) (z : r.toNat * (2 * c.toNat + 4) ≤ 60000) (b : UInt8) (n : Nat) (hn : n < 2 ^ 32) :
    ∃ t, Waits s {} t (m (eventB 6 b n ++ first0 c r)) := by
  let t : St := ⟨c, r, 0, 0, 0, 0, 0, 0, [], [], List.replicate (r.toNat * (2 * c.toNat + 4)) 0⟩
  have f : Fit t := ⟨c0, c1, r0, z, Nat.zero_le _, Nat.zero_le _, (by decide : 0 < 256), (by decide : 0 < 2 ^ 32), ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩, Nat.zero_le _, List.length_replicate⟩
  have e : first0 c r = t.bytes := by
    have : List.replicate (23 + r.toNat * (2 * c.toNat + 4)) (0 : UInt8) = List.replicate 23 0 ++ List.replicate (r.toNat * (2 * c.toNat + 4)) 0 := by rw [List.replicate_append_replicate]
    unfold first0; rw [this]; simp only [St.bytes, St.head, St.tail, t]; simp [le4, List.replicate_succ]
  have g : t.grid = gridB s [] := by
    unfold gridB Step.last; rw [show wide' s = r.toNat * (2 * c.toNat + 4) by unfold wide'; rw [hc, hr], show linesB s.cols [] = [] from rfl, List.append_nil, List.length_replicate, Nat.sub_self]; rfl
  have w := run_ends (b := b) (why := []) f s hc hn (Nat.zero_le _); rw [List.append_nil] at w
  rw [e, w]
  refine ⟨_, waits (t := t.over s []) ⟨next_fit f ⟨fun c hc => absurd hc List.not_mem_nil, Nat.zero_le _⟩ 0 _, hc, hr, rfl, rfl, rfl, ?_, ⟨Nat.zero_le _, rfl, rfl, fun q => absurd rfl q⟩⟩⟩
  have e2 : firstL t = [] := if_neg (show ¬ (0 : UInt8) &&& 1 = 1 by decide)
  unfold St.over; rw [e2, if_pos rfl, List.append_nil]; exact grid_next f hc hr g [] 0 []
/-! ## What the bytes of an answer say -/
theorem rcd_len (k a b c : UInt64) (o : Text) : (Brain.rcd k a b c o).length = o.length + 16 := by unfold Brain.rcd; simp only [Script.w4_eq]; simp [le4]
/-- behind its records, 1024 bytes, stands what they copy from -/
theorem body {r b : Text} (hr : r.length ≤ 1008) (hb : b.length < 2 ^ 32) : (answer r b).drop 1024 = b := by
  rw [Call.answer_eq hr hb, show 1024 = 1022 + 1 + 1 from rfl, List.drop_succ_cons, List.drop_succ_cons, ← List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]; rfl
theorem key_body (t : St) (q : Text) (h : (t.bytes ++ q).length < 2 ^ 32) : ((Ask.key t q).bytes).drop 1024 = t.bytes ++ q := body (by simp [nxt, Brain.run, ce, Brain.pk, cp, kept, who, rcd_len]) h
theorem seen_body (t : St) (h : t.bytes.length < 2 ^ 32) : ((Ask.seen t).bytes).drop 1024 = t.bytes := body (by simp [tell, nxt, Brain.run, ce, Brain.pk, cp, kept, who, rcd_len]) h
theorem goOn_body (t : St) (a b : Nat) (h : t.bytes.length < 2 ^ 32) : ((Ask.goOn t a b).bytes).drop 1024 = t.bytes := body (by simp [tell, nxt, Brain.run, ce, Brain.pk, cp, kept, who, rcd_len]) h
theorem waits_view {s : Screen} {a : Prompt.Session} {t : St} {out : Text} (h : Waits s a t out) : Step.last (wide' s) (out.drop 1024) = view s a := by
  obtain ⟨q, rfl, ql, H, d⟩ := h
  have := size_le t H.fit
  rw [key_body t q (by rw [List.length_append]; omega), ← size_wide H.cols H.rows]; exact d
/-- what is on the screen at the end, if one pipeline ran, as `f` answers -/
def endsWith (f : Text → Text) (s : Screen) (u : Text) (r : Shell.Ran) (why : Text) : Text :=
  let b1 := (f (eventB 8 r.status 5 ++ (u ++ ranSee r))).drop 1024
  let b2 := (f (eventB 9 0 0 ++ (b1 ++ r.output))).drop 1024
  Step.last (wide' s) ((f (eventB 6 0 0 ++ (b2 ++ why))).drop 1024)
theorem shows_view {s : Screen} {b : Prompt.Session} {u : St} {r : Shell.Ran} {why : Text} (h : Shows s b u [r] (some why)) : endsWith m s u.bytes r why = view s b := by
  cases h with
  | ran t1 f1 f2 h1 h2 h3 =>
    cases h3 with
    | over h3 =>
      unfold endsWith; dsimp only
      have := size_le _ (f1 5 (by decide)); have := size_le _ f2
      rw [h1 5 (by decide), seen_body _ (by omega), h2 5 (by decide) 0 0 (by decide), goOn_body _ _ _ (by omega)]
      exact waits_view (h3 0 0 (by decide))
/-! ## Bites: a small screen, one pipeline -/
def s6 : Screen := ⟨45, 6, 1, 1, fun _ _ _ => 0⟩
def a6 : Prompt.Session := { line := txt "echo hi" }
def t6 : St := ⟨45, 6, 0, 1, 0, 0, 0, 0, txt "echo hi", [], List.replicate 564 0⟩
def r6 : Shell.Ran := ⟨[([txt "echo", txt "hi"], none)], 0, txt "hi\n", txt "a message\n"⟩
def lines6 : List Prompt.Line := [.old (.typed (txt "echo hi")), .ran (txt "echo hi"), .old (.output (txt "hi") true), .old (.message (txt "a message")), .old (.message (txt "why"))]
deriving instance DecidableEq for Line
deriving instance DecidableEq for Prompt.Line
def b6 : Prompt.Session := { above := lines6, paper := ⟨r6.output, Prompt.room s6 r6, 0⟩ }
theorem fit6 : Fit t6 := ⟨by decide, by decide, by decide, by decide +kernel, by decide, by decide, by decide, by decide, ⟨by unfold Typed; decide +kernel, by decide +kernel⟩, by decide, by decide +kernel⟩
theorem fits6 : FitsR r6 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by unfold Plain' Call.Big Script.big; decide +kernel⟩
/-- the end that is meant: every assumption is so -/
theorem shows6 : Shows s6 b6 t6 [r6] (some (txt "why")) :=
  list_shows (s := s6) (why := some (txt "why")) (fun w h => by cases h; decide +kernel) [r6] (A := []) (p := ⟨[], 0, 0⟩) (fun r h => by rw [List.mem_singleton.1 h]; exact fits6) fit6 rfl rfl (by decide +kernel) ⟨by decide, rfl, rfl, fun q => absurd rfl q⟩ (by decide +kernel) rfl rfl rfl
/-- **the theorem would be false** if a line said another command, if the line that says what ran was missing, if a message stood above the output, if the reason was missing, or if anything else stood there -/
theorem ends_bite : ∀ ls ∈ [lines6.set 1 (.ran (txt "echo ho")), lines6.eraseIdx 1, [lines6[0], lines6[1], lines6[3], lines6[2], lines6[4]], lines6.take 4, .old (.output (txt "x") true) :: lines6 ++ [.old (.output (txt "x") true)]],
    ∀ b : Prompt.Session, b.above = ls → b.line = [] → ¬ Shows s6 b t6 [r6] (some (txt "why")) := by
  intro ls hl b h1 h2 h
  have e := (shows_view h).symm.trans (shows_view shows6); unfold view at e; rw [h1, h2] at e
  exact (by decide +kernel : ∀ ls ∈ [lines6.set 1 (.ran (txt "echo ho")), lines6.eraseIdx 1, [lines6[0], lines6[1], lines6[3], lines6[2], lines6[4]], lines6.take 4, .old (.output (txt "x") true) :: lines6 ++ [.old (.output (txt "x") true)]], gridB s6 (ls ++ [.old (.typing [])]) ≠ gridB s6 (b6.above ++ [.old (.typing [])])) ls hl e
end Show
