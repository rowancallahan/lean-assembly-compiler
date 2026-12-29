-- SPDX-License-Identifier: GPL-2.0-only
import Round
/-! # What the pieces of `drive` write stands behind what was there before -/

namespace Base
/-- not by `rfl`: with a lemma that holds by `rfl`, `simp` lets the kernel compare the two sides, and it would calculate the records -/
theorem nil_app (l : List UInt8) : [] ++ l = l := by have h : ∀ k : List UInt8, k = [] → k ++ l = l := (by intro k hk; rw [hk, List.nil_append]); exact h [] rfl
syntax "app1" : tactic
macro_rules | `(tactic| app1) => `(tactic| simp only [Drive.nxt, Drive.run, Drive.halt, ce_eq, cp_eq, pk_eq, rcd_eq, nil_app, List.append_assoc])
theorem tell_app (x : List UInt8) (b : UInt64) (o : List UInt8) : Drive.tell x b o = o ++ Drive.tell x b [] := by
  unfold Drive.tell; rw [step_app, step_app (o := Drive.pk x _ _ [])]; app1
theorem came_app (x : List UInt8) (n : UInt64) (o : List UInt8) : Drive.came x n o = o ++ Drive.came x n [] := by
  unfold Drive.came; rw [step_app, step_app (o := Drive.cp ..)]; app1
theorem tool_app (x : List UInt8) (t n : UInt64) (o : List UInt8) : Drive.tool x t n o = o ++ Drive.tool x t n [] := by unfold Drive.tool; app1
theorem look_app (x : List UInt8) (n w m t : UInt64) (o : List UInt8) : Drive.look x n w m t o = o ++ Drive.look x n w m t [] := by unfold Drive.look; app1
theorem dirs_app (x : List UInt8) (n : UInt64) (o : List UInt8) : Drive.dirs x n o = o ++ Drive.dirs x n [] := by unfold Drive.dirs; app1
theorem tree_app (x : List UInt8) (y n : UInt64) (o : List UInt8) : Drive.tree x y n o = o ++ Drive.tree x y n [] := by
  unfold Drive.tree; dsimp only; split
  · exact tell_app ..
  · app1
theorem fail_app (x : List UInt8) (c : UInt64) (o : List UInt8) : Drive.fail x c o = o ++ Drive.fail x c [] := by
  unfold Drive.fail; split
  · rw [tree_app, tree_app (o := Drive.ce ..)]; app1
  · exact tell_app ..
theorem begin_app (x : List UInt8) (o : List UInt8) : Drive.begin' x o = o ++ Drive.begin' x [] := by unfold Drive.begin' Drive.dirs; app1
theorem found_app (x : List UInt8) (n : UInt64) (o : List UInt8) : Drive.found x n o = o ++ Drive.found x n [] := by
  unfold Drive.found; split
  · exact came_app ..
  split
  · exact begin_app ..
  · exact tree_app ..
theorem big_app (x : List UInt8) (o : List UInt8) : Drive.big x o = o ++ Drive.big x [] := by
  unfold Drive.big; split
  · exact tell_app ..
  split
  · exact begin_app ..
  · exact tree_app ..
theorem ask_app (x : List UInt8) (p n k t c : UInt64) (o : List UInt8) : Drive.ask x p n k t c o = o ++ Drive.ask x p n k t c [] := by
  unfold Drive.ask; split
  · exact fail_app ..
  split
  · exact fail_app ..
  · app1
theorem name_app (x : List UInt8) (i : UInt64) (o : List UInt8) : Drive.name x i o = o ++ Drive.name x i [] := by
  unfold Drive.name; split
  · rw [ask_app, ask_app (o := Drive.cp ..)]; app1
  · rw [ask_app, ask_app (o := Drive.cp ..)]; app1
theorem more_app (x : List UInt8) (s c : UInt64) (o : List UInt8) : Drive.more x s c o = o ++ Drive.more x s c [] := by
  unfold Drive.more; dsimp only; rw [ask_app, ask_app (o := Drive.cp ..)]; app1
theorem draw_app (x : List UInt8) (a z : UInt64) (o : List UInt8) : Drive.draw x a z o = o ++ Drive.draw x a z [] := by unfold Drive.draw; app1
theorem key_app (x : List UInt8) (o : List UInt8) : Drive.key x o = o ++ Drive.key x [] := by unfold Drive.key; app1
theorem dev_app (x : List UInt8) (i n s : UInt64) (o : List UInt8) : Drive.dev x i n s o = o ++ Drive.dev x i n s [] := by
  unfold Drive.dev; split
  · app1
  · exact step_app ..
theorem open_app (x : List UInt8) (n : UInt64) (o : List UInt8) : Drive.open' x n o = o ++ Drive.open' x n [] := by
  unfold Drive.open'; dsimp only; split
  · app1
  split
  · rw [look_app, look_app (o := Drive.cp ..)]; app1
  · rw [look_app, look_app (o := Drive.cp ..)]; app1
theorem start_app (x : List UInt8) (n : UInt64) (o : List UInt8) : Drive.start x n o = o ++ Drive.start x n [] := by
  unfold Drive.start; dsimp only; split
  · app1
  split
  · app1
  · rw [tool_app, tool_app (o := Drive.ce ..)]; app1
theorem halt_app' (x : List UInt8) (o : List UInt8) : Drive.halt x o = o ++ Drive.halt x [] := halt_app x o
end Base
