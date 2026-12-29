-- SPDX-License-Identifier: GPL-2.0-only
import ProgramFat
import Session
/-! # A directory of a FAT32 disk as text: what the disk has at a path that ends in `/`. A disk `D` is a function from the number of a sector to its 512 bytes; `vol`, `find`, `entries` .. are nano's FAT32 specification. -/
namespace Dir
open Fat
/-- A byte of a name: itself if it is visible and none of `.`, `/`, `\`; else `\x` and two digits. -/
def byteText (b : UInt8) : Text := if 32 < b ∧ b < 127 ∧ b ≠ 46 ∧ b ≠ 47 ∧ b ≠ 92 then [b] else txt "\\x" ++ [hex (b.toNat / 16), hex (b.toNat % 16)]
/-- without the spaces at the end -/
def trim (t : Text) : Text := (t.reverse.dropWhile (· == 32)).reverse
/-- The name in an entry: 8 bytes, 3 bytes. The long names that Windows shows are other entries, and are left out. -/
def nameText (e : List UInt8) : Text :=
  let ext := trim ((e.drop 8).take 3)
  (trim (e.take 8)).flatMap byteText ++ if ext = [] then [] else 46 :: ext.flatMap byteText
/-- `1234 NAME.TXT`, the size in bytes, or `dir NAME/`. -/
def lineOf (e : List UInt8) : Text := (if isDir e then txt "dir " ++ nameText e ++ txt "/" else digits (le e 28 4) ++ txt " " ++ nameText e) ++ [10]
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
def text (es : List (List UInt8)) : Text := (es.filter listed).flatMap lineOf
/-- **A directory as text.** -/
def listing (D : Nat → List UInt8) (path : List (List UInt8)) : Option Text :=
  (vol (D 0)).bind fun V => (into D V path V.root).bind fun c => (all D V 4096 c).map text
end Dir
