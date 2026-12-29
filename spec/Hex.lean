-- SPDX-License-Identifier: GPL-2.0-only
import Tools
/-! # What `hex` shows: each 16 bytes in a line, `00010  48 65 6c 6c 6f 0a                                Hello.` -/
namespace Hex
def digit (n : Nat) : UInt8 := (if n < 10 then 48 + n else 87 + n).toUInt8
def byte (b : UInt8) : List UInt8 := [32, digit (b.toNat / 16), digit (b.toNat % 16)]
/-- the place of the first byte, the 16 bytes as numbers, and as letters: a dot for one that is no visible character. Only the numbers are to be trusted: a dot may be a dot. -/
def row (p : Nat) (l : List UInt8) : List UInt8 :=
  [digit (p / 65536 % 16), digit (p / 4096 % 16), digit (p / 256 % 16), digit (p / 16 % 16), digit (p % 16), 32] ++ l.flatMap byte ++ List.replicate (3 * (16 - l.length) + 2) 32 ++ l.map (fun b => if 32 < b ∧ b < 127 then b else 46) ++ [10]
def rows (p : Nat) (l : List UInt8) : List UInt8 := if _h : l = [] then [] else row p (l.take 16) ++ rows (p + 16) (l.drop 16)
termination_by l.length
decreasing_by have := List.length_pos_iff.2 _h; simp; omega
/-- it takes no words -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 := if args = [] then (0, rows 0 inp) else (1, [])
end Hex
