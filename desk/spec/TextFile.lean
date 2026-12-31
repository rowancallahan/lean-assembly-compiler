-- SPDX-License-Identifier: GPL-2.0-only
import Marked
import Desk
/-! # What a pane shows of a text
`draw` and its `marks` are those of the trusted screen, word for word from ../../spec/Session.lean: a visible byte is its letter, plain; every other one is a mark, `dim`. -/
namespace Desk
open Look
/-- the lines of a file, without their newlines; with each, if it had one. `l`: the line so far -/
def fileLines (l : Text) : Text → List (Text × Bool)
  | [] => if l = [] then [] else [(l, false)]
  | b :: t => if b = 10 then (l, true) :: fileLines [] t else fileLines (l ++ [b]) t
/-- its cells; a `%` as a mark behind a last line without a newline -/
def lineCells (l : Text × Bool) : List Cell := draw 0 l.1 ++ if l.2 then [] else [⟨37, true⟩]
inductive Show where
  | cell (c : Cell)
  | left       -- a red `<`: something is to the left
  | right      -- a red `>`: something is to the right
  | nothing
  deriving DecidableEq
/-- column `i` of `n`, if the pane is moved to the right by `c` cells. The first column is `<` if it is moved, the last one `>` if the line goes on -/
def column (l : List Cell) (c n i : Nat) : Show :=
  if i = 0 ∧ (0 < c ∧ l ≠ []) then .left else if i + 1 = n ∧ c + i + 1 < l.length then .right else match l[c + i]? with | some k => .cell k | none => .nothing
/-- the pixels: plain is white, a mark is blue-green -/
def Show.ink (f : Font) (a b : Nat) : Show → Colour
  | .cell c => UInt64.ofNat (f.ink c.letter.toNat a b) * if c.dim then 257 else 65793
  | .left => UInt64.ofNat (f.ink 60 a b) * 65536
  | .right => UInt64.ofNat (f.ink 62 a b) * 65536
  | .nothing => UInt64.ofNat (f.ink 32 a b) * 65793
/-- the text `t` in a pane, at the position `pos` (see `Pane.move`): whole letters only, to the right and below -/
def textPane (f : Font) (t : Text) (pos : Nat) : Drawing := fun w h a b =>
  if f.high * (b / f.high + 1) ≤ h ∧ a / f.wide < w / f.wide then
    match (fileLines [] t)[pos % 4096 + b / f.high]? with
    | some l => (column (lineCells l) (pos / 4096 * 40) (w / f.wide) (a / f.wide)).ink f (a % f.wide) (b % f.high)
    | none => 0
  else 0
end Desk
