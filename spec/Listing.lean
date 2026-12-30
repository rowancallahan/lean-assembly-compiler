-- SPDX-License-Identifier: GPL-2.0-only
import ProgramFat
import Session
/-! # A directory of a FAT32 disk as text: what the disk has at a path that ends in `/`. A disk `D` is a function from the number of a sector to its 512 bytes; `vol`, `find`, `entries` .. are nano's FAT32 specification. -/
namespace Dir
open Fat
/-- A byte of a name: itself if it is visible, and none of `a` to `z` and `" ' * . / : < > ? \ |`; else a mark, `\x` and two digits. Except for `'` all these do not belong in a short name, and typed they would mean something else: a small letter its capital, `1:X` a disk, `'` a quote. -/
def byteText (b : UInt8) : Text := if 32 < b ∧ b < 127 ∧ ¬(97 ≤ b ∧ b ≤ 122) ∧ b ∉ txt "\"'*./:<>?\\|" then [b] else txt "\\x" ++ [hex (b.toNat / 16), hex (b.toNat % 16)]
/-- without the spaces at the end -/
def trim (t : Text) : Text := (t.reverse.dropWhile (· == 32)).reverse
/-- The short name in an entry: 8 bytes, 3 bytes. Only it opens the file. If the 8 are all spaces, the first is shown, `\x20`, so that there is something to type. -/
def nameText (e : List UInt8) : Text :=
  let name := trim (e.take 8)
  let ext := trim ((e.drop 8).take 3)
  (if name = [] then [32] else name).flatMap byteText ++ if ext = [] then [] else 46 :: ext.flatMap byteText
/-! ## The long name, as Windows shows it
It is in entries of its own, called pieces, directly in front of the short one. It is a claim of the disk and opens nothing. -/
/-- the 13 characters of 16 bits in a piece -/
def units (e : List UInt8) : List Nat := [1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 28, 30].map (le e · 2)
/-- The long name in the pieces `ps`, which stand in this order on the disk: the last one first. None if it is not complete: up to 20 pieces with the numbers n, n - 1 .. 1, the first one marked with 64 as the last of the name; the name ends in it, by a 0 or because it is full; behind the 0 only 0xFFFF; at most 255 characters. -/
def longOf (ps : List (List UInt8)) : Option (List Nat) :=
  let n := ps.length
  let all := ps.reverse.flatMap units
  let name := all.takeWhile (· ≠ 0)
  if n ≤ 20 ∧ (ps.reverse.map fun e => (e.getD 0 0).toNat) = (List.range n).map (fun i => if i + 1 = n then i + 65 else i + 1)
    ∧ 13 * (n - 1) < name.length ∧ name.length ≤ 255 ∧ (all.drop (name.length + 1)).all (· = 65535) then some name else none
/-- A character: itself if it is visible ASCII or a space, and none of `'`, `/`, `\`; else `\u` and four digits. So nothing else can end the quotes, turn the text round or be invisible. -/
def unitText (c : Nat) : Text := if 32 ≤ c ∧ c < 127 ∧ c ≠ 39 ∧ c ≠ 47 ∧ c ≠ 92 then [c.toUInt8] else txt "\\u" ++ [hex (c / 4096 % 16), hex (c / 256 % 16), hex (c / 16 % 16), hex (c % 16)]
/-- what a line says of the pieces in front of its entry that have its sum -/
def longText (ps : List (List UInt8)) : Text := if ps = [] then [] else match longOf ps with
  | some name => txt " long '" ++ name.flatMap unitText ++ txt "'"
  | none => txt " long name damaged"
/-- `1234 NAME.TXT`, the size in bytes, or `dir NAME/`; then the long name, if there is one: `1234 RENT20~1.TXT long 'Rent 2026.txt'` -/
def lineOf (ps : List (List UInt8)) (e : List UInt8) : Text := (if isDir e then txt "dir " ++ nameText e ++ txt "/" else digits (le e 28 4) ++ txt " " ++ nameText e) ++ longText ps ++ [10]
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
/-- The entries as lines. `ps`: pieces of a long name, all with the same sum, stand directly in front; `lost` pieces before them belong to no entry. How many these are is said at the end. -/
def tell (ps : List (List UInt8)) (lost : Nat) : List (List UInt8) → Text
  | [] => if lost + ps.length = 0 then [] else digits (lost + ps.length) ++ txt " pieces of long names belong to nothing" ++ [10]
  | e :: t =>
    if e.getD 0 0 = 0xE5 then tell [] (lost + ps.length) t      -- deleted
    else if piece e then (if ∀ p ∈ ps, p.getD 13 0 = e.getD 13 0 then tell (ps ++ [e]) lost t else tell [e] (lost + ps.length) t)
    else if listed e then (if ∀ p ∈ ps, p.getD 13 0 = sumOf (e.take 11) then lineOf ps e ++ tell [] lost t else lineOf [] e ++ tell [] (lost + ps.length) t)
    else tell [] (lost + ps.length) t
/-- The entries of the directory at a path. -/
def inside (D : Nat → List UInt8) (path : List (List UInt8)) : Option (List (List UInt8)) :=
  (vol (D 0)).bind fun V => (into D V path V.root).bind fun c => all D V 4096 c
/-- **A directory as text.** -/
def listing (D : Nat → List UInt8) (path : List (List UInt8)) : Option Text := (inside D path).map (tell [] 0)
end Dir
