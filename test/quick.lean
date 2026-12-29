-- SPDX-License-Identifier: GPL-2.0-only
-- For fuzz.py, which puts this behind `outputLines` in a copy of Session.lean before it compiles it: the same function, without a long time for a long line. Lean checks that it is the same.
def quickLines (r : Text) : Text → List Line
  | [] => if r = [] then [] else [.output r.reverse false]
  | b :: t => if b = 10 then .output r.reverse true :: quickLines [] t else quickLines (b :: r) t
def quickly (l t : Text) : List Line := quickLines l.reverse t
@[csimp] theorem outputLines_quick : @outputLines = @quickly := by
  funext l t; unfold quickly; induction t generalizing l with
  | nil => simp [outputLines, quickLines]
  | cons b t ih => rw [outputLines, quickLines, ih, ih]; simp
