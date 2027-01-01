-- SPDX-License-Identifier: GPL-2.0-only
import Called
/-! # A program gives something
nano's code says 1, and not 0, if its output is empty, and then the base stops (`Fails`, proofs/Called.lean). The three that `sys` starts behind the prompt always give at least one byte: what is written to the screen (1), the words of the line (2), where the file is (3). Of 4, the page tables, that is not so: it gives nothing if it is asked for bad ones; but it runs at the start only. -/
set_option autoImplicit false
namespace Sand
theorem put_some (o : List UInt8) (b : UInt64) : _root_.put o b ≠ [] := by unfold _root_.put; simp
theorem show_gives (x : List UInt8) : Show.m x ≠ [] := by unfold Show.m; exact put_some _ _
theorem words_gives (x : List UInt8) : Words.m x ≠ [] := by unfold Words.m; exact put_some _ _
theorem p4_some (x o : List UInt8) (a : UInt64) : Fat.p4 x o a ≠ [] := by unfold Fat.p4; exact put_some _ _
theorem fin_some (c : UInt64) (x o : List UInt8) (h : o ≠ []) : Fat.fin c x o ≠ [] := by unfold Fat.fin; split; exact put_some _ _; exact h
theorem fi_some : ∀ (n : Nat) (x : List UInt8) (b c k : UInt64) (o : List UInt8), o ≠ [] → Fat.fi n x b c k o ≠ []
  | 0, x, b, c, k, o, h => by unfold Fat.fi; split; exact fin_some _ _ _ h; exact put_some _ _
  | n + 1, x, b, c, k, o, h => by
    unfold Fat.fi; dsimp only; repeat' split
    all_goals first | exact fin_some _ _ _ h | exact put_some _ _ | exact p4_some _ _ _ | exact fi_some n _ _ _ _ _ (p4_some _ _ _)
theorem fat_gives (x : List UInt8) : Fat.m x ≠ [] := by
  unfold Fat.m; dsimp only; repeat' split
  all_goals first | exact put_some _ _ | exact p4_some _ _ _ | exact fi_some _ _ _ _ _ _ (p4_some _ _ _)
/-- so behind one of these the base stops only if it may fail -/
theorem gives [P : Progs] {k : Nat} (h : k = 1 ∨ k = 2 ∨ k = 3) (x : List UInt8) : P.sem k x ≠ [] := by
  rcases h with rfl | rfl | rfl
  · rw [P.shows]; exact show_gives x
  · rw [P.words]; exact words_gives x
  · rw [P.fat]; exact fat_gives x
end Sand
