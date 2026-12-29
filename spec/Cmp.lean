-- SPDX-License-Identifier: GPL-2.0-only
import Tools
/-! # What `cmp` shows: the first place where two files differ. It always says something; the status is 0 only if they are the same. -/
namespace Cmp
def say (s : String) : List UInt8 := s.toList.map Char.toUInt8
/-- how many bytes at the start are the same -/
def common : List UInt8 → List UInt8 → Nat
  | a :: f, b :: g => if a = b then common f g + 1 else 0
  | _, _ => 0
/-- bytes and lines are counted from 1 on -/
def spec (_args : List (List UInt8)) (files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 := match files with
  | [f, g] =>
    let k := common f g
    if k = f.length ∧ k = g.length then (0, say "the same, " ++ digits k ++ say " bytes\n")
    else if k = f.length then (1, say "the first file ends after " ++ digits k ++ say " bytes, the second goes on\n")
    else if k = g.length then (1, say "the second file ends after " ++ digits k ++ say " bytes, the first goes on\n")
    else (1, say "they differ at byte " ++ digits (k + 1) ++ say ", in line " ++ digits ((f.take k).count 10 + 1) ++ [10])
  | _ => (2, say "cmp takes two files\n")
end Cmp
