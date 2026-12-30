-- SPDX-License-Identifier: GPL-2.0-only
import Shell
/-! # The tape: a command as one row of bytes, for the programs
`parse` writes it, `step` will follow it from left to right. It has no jumps: where a condition fails, the reader goes on to the `else` or the end that belongs to it, and counts what begins and ends between. The numbers below 32 are signs; a typed letter is never one of them, but for the new line, 10. -/
namespace Shell
/-- a letter of a word; 1 and 2: a `*` or `?` that stands for names -/
def Piece.code : Piece → Text
  | .quote => []
  | .lit b q => if q then [b] else if b = 42 then [1] else if b = 63 then [2] else [b]
  | .var x => 3 :: x ++ [4]
  | .status => [5]
/-- a word: 12, its letters, 15 -/
def wordCode (w : Word) : Text := 12 :: w.flatMap Piece.code ++ [15]
/-- one in which `*` and `?` are letters -/
def flatCode (w : Word) : Text := 12 :: w.flatMap (fun | .lit b _ => [b] | p => p.code) ++ [15]
/-- a tool: 21, its words; 11 and its file, if it has one -/
def Simple.code (c : Simple) : Text := 21 :: c.words.flatMap wordCode ++ match c.file with | none => [] | some f => 11 :: wordCode f
def Cmd.code : Cmd → Text
  | .pipe l => l.flatMap Simple.code ++ [22]
  | .set x w => 23 :: x ++ 4 :: flatCode w
  | .then' a b => a.code ++ b.code
  | .and a b => a.code ++ 24 :: b.code ++ [27]
  | .or a b => a.code ++ 25 :: b.code ++ [27]
  | .cond c a b => c.code ++ 26 :: a.code ++ 28 :: b.code ++ [27]
  | .each x l a => 30 :: x ++ 4 :: l.flatMap wordCode ++ 31 :: a.code ++ [27]
  | .nothing => [29]
  | .blank => []
/-- what `parse` answers -/
def Res.code : Res Cmd → Text
  | .ok c => 0 :: c.code
  | .no why => 1 :: why
  | .more => [2]
end Shell
