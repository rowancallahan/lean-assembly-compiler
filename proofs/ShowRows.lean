-- SPDX-License-Identifier: GPL-2.0-only
import ShowTalk
/-! # The lines of spec/Prompt.lean as rows of bytes, and how nano/next/step.lean writes them -/
namespace Show
open Step (rowBytes rowsBytes last)
def barOf : Prompt.Line → Bar | .old l => l.bar | .ran _ => .ran | .open' _ => .goesOn
def cellsOf : Prompt.Line → List Cell | .old l => l.cells | .ran t | .open' t => draw 0 t
theorem rows_of (s : Screen) (l : Prompt.Line) : Prompt.Line.rows s l = fold s.cols (barOf l) (cellsOf l) := by cases l <;> rfl
/-- the rows of these lines, each `2 * n + 4` bytes -/
def linesB (n : Nat) (ls : List Prompt.Line) : Text := ls.flatMap fun l => rowBytes n (barOf l) (cellsOf l)
theorem linesB_append (n : Nat) (a b : List Prompt.Line) : linesB n (a ++ b) = linesB n a ++ linesB n b := by simp [linesB]
theorem linesB_cons (n : Nat) (a : Prompt.Line) (b : List Prompt.Line) : linesB n (a :: b) = rowBytes n (barOf a) (cellsOf a) ++ linesB n b := by simp [linesB]
theorem linesB_old (n : Nat) (ls : List Line) : linesB n (ls.map .old) = rowsBytes n ls := by unfold linesB rowsBytes; rw [List.flatMap_map]; rfl
def wide' (s : Screen) : Nat := s.rows * (2 * s.cols + 4)
/-- **the rows that must be on the screen**: the last ones of all lines; at first the screen is empty -/
def gridB (s : Screen) (ls : List Prompt.Line) : Text := last (wide' s) (List.replicate (wide' s) 0 ++ linesB s.cols ls)
theorem gridB_len (s : Screen) (ls : List Prompt.Line) : (gridB s ls).length = wide' s := Step.last_len _ _ (by simp)
/-- more lines below: the last rows of what was there, and of them -/
theorem gridB_more (s : Screen) (a b : List Prompt.Line) : last (wide' s) (gridB s a ++ linesB s.cols b) = gridB s (a ++ b) := by
  unfold gridB; rw [Step.last_last _ _ _ (by simp), linesB_append, List.append_assoc]
theorem tall (s : Screen) (hs : 0 < s.cols) (ls : List Prompt.Line) : (linesB s.cols ls).length = (2 * s.cols + 4) * (ls.flatMap (Prompt.Line.rows s)).length := by
  induction ls with
  | nil => simp [linesB]
  | cons l ls ih => rw [linesB_cons, List.length_append, ih, List.flatMap_cons, List.length_append, Nat.mul_add, rows_of, Step.rows_len _ hs]
/-! ## Rows of bytes that are not in the input -/
theorem wideB_is : ∀ n b i e p, wideB n b i e p = wide n b i e p
  | 0, _, _, _, _ => rfl
  | n + 1, b, i, e, p => by rw [wideB, wide, wideB_is n]
theorem solidB_is : ∀ n b i e t, solidB n b i e t = solid n b i e t
  | 0, _, _, _, _ => rfl
  | n + 1, b, i, e, t => by rw [solidB, solid, solidB_is n]
theorem cel_any (x y : List UInt8) (c w p l k o) : cel x c w p l k o = cel y c w p l k o := rfl
theorem dash_any (x y : List UInt8) (c w) : ∀ n p o, dash n x c w p o = dash n y c w p o
  | 0, _, _ => rfl
  | n + 1, p, o => by rw [dash, dash, dash_any x y c w n]; rfl
theorem byt_any (x y : List UInt8) (c w p b t o) : byt x c w p b t o = byt y c w p b t o := by unfold byt; rw [dash_any x y]; rfl
theorem drwB_is (x : List UInt8) : ∀ n b c w i e t p o, drwB n x b c w i e t p o = drw n b c w i e t p o
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, b, c, w, i, e, t, p, o => by rw [drwB, drw, drwB_is x n, byt_any x b]
theorem fill_any (x y : List UInt8) : ∀ n k i o, fill n x k i o = fill n y k i o
  | 0, _, _, _ => rfl
  | n + 1, k, i, o => by rw [fill, fill, fill_any x y n]
theorem pad_any (x y : List UInt8) (c p o) : pad x c p o = pad y c p o := by unfold pad; simp only [fill_any x y]
/-- the row of a text that the program has made -/
theorem rowB_row (x : List UInt8) (c w k : UInt64) (b o : Text) : rowB x c w k b o = row b c w 0 (len b) k o := by
  unfold rowB row; dsimp only; simp only [wideB_is, solidB_is, drwB_is, pad_any x b]; rfl
end Show
