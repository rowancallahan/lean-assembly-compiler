-- SPDX-License-Identifier: GPL-2.0-only
import ProgramFat
import Session
/-! # A directory of a FAT32 disk as text: what the disk has at a path that ends in `/`. A disk `D` is a function from the number of a sector to its 512 bytes; `vol`, `find`, `entries` .. are nano's FAT32 specification. -/
namespace Dir
open Fat
/-- A byte of a name: itself if it is visible, and none of `.`, `/`, `\`, `a` to `z`; else `\x` and two digits. Small letters do not belong in a short name, and a typed path is read in capitals: `a.txt` must not stand for an entry that `cat a.txt` does not open. -/
def byteText (b : UInt8) : Text := if 32 < b ∧ b < 127 ∧ b ≠ 46 ∧ b ≠ 47 ∧ b ≠ 92 ∧ ¬(97 ≤ b ∧ b ≤ 122) then [b] else txt "\\x" ++ [hex (b.toNat / 16), hex (b.toNat % 16)]
/-- without the spaces at the end -/
def trim (t : Text) : Text := (t.reverse.dropWhile (· == 32)).reverse
/-- The name in an entry: 8 bytes, 3 bytes. A long name, as Windows shows it, is in other entries; it is not shown, only that there is one. -/
def nameText (e : List UInt8) : Text :=
  let ext := trim ((e.drop 8).take 3)
  (trim (e.take 8)).flatMap byteText ++ if ext = [] then [] else 46 :: ext.flatMap byteText
/-- `1234 NAME.TXT`, the size in bytes, or `dir NAME/`; `more`: it also has a long name. -/
def lineOf (more : Bool) (e : List UInt8) : Text := (if isDir e then txt "dir " ++ nameText e ++ txt "/" else digits (le e 28 4) ++ txt " " ++ nameText e) ++ (if more then txt " long name" else []) ++ [10]
/-- Not deleted, not the disk's label, not a piece of a long name. -/
def listed (e : List UInt8) : Bool := e.getD 0 0 ≠ 0xE5 ∧ e.getD 11 0 &&& 8 = 0
section
variable (D : Nat → List UInt8) (V : Vol)
def clusterEntries (c : Nat) : List (List UInt8) := (List.range' (first V c) V.per).flatMap fun s => entries (D s)
/-- The entries of the directory that begins at cluster `c`: up to one that begins with a 0, or to the end of its last cluster. None: the disk is damaged, or there are more than `n` clusters. -/
def all : Nat → Nat → Option (List (List UInt8))
  | 0, _ => none
  | n + 1, c =>
    if ok V c then
      let es := (clusterEntries D V c).takeWhile (·.getD 0 0 != 0)
      if es.length < (clusterEntries D V c).length ∨ 0x0FFFFFF8 ≤ after D V c then some es else (all n (after D V c)).map (es ++ ·)
    else none
/-- The first cluster of the directory at a path. -/
def into : List (List UInt8) → Nat → Option Nat
  | [], c => some c
  | name :: t, c => (find D V name 4096 c).bind fun e => if isDir e then into t (cluster e) else none
end
/-- A piece of a long name. Its byte 13 is the sum of the short name to which it belongs. -/
def piece (e : List UInt8) : Bool := e.getD 11 0 &&& 63 = 15
def sumOf (name : List UInt8) : UInt8 := name.foldl (fun s b => s / 2 + s % 2 * 128 + b) 0
/-- The entries as lines. `n` pieces of a long name with the sum `k` stand directly in front; `lost` pieces before them belong to no entry. How many these are is said at the end. -/
def tell (n : Nat) (k : UInt8) (lost : Nat) : List (List UInt8) → Text
  | [] => if lost + n = 0 then [] else digits (lost + n) ++ txt " pieces of long names belong to nothing" ++ [10]
  | e :: t =>
    if e.getD 0 0 = 0xE5 then tell 0 0 (lost + n) t      -- deleted
    else if piece e then (if n = 0 ∨ e.getD 13 0 = k then tell (n + 1) (e.getD 13 0) lost t else tell 1 (e.getD 13 0) (lost + n) t)
    else if listed e then (if n ≠ 0 ∧ sumOf (e.take 11) = k then lineOf true e ++ tell 0 0 lost t else lineOf false e ++ tell 0 0 (lost + n) t)
    else tell 0 0 (lost + n) t
/-- The entries of the directory at a path. -/
def inside (D : Nat → List UInt8) (path : List (List UInt8)) : Option (List (List UInt8)) :=
  (vol (D 0)).bind fun V => (into D V path V.root).bind fun c => all D V 4096 c
/-- **A directory as text.** -/
def listing (D : Nat → List UInt8) (path : List (List UInt8)) : Option Text := (inside D path).map (tell 0 0 0)
end Dir
