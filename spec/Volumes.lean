-- SPDX-License-Identifier: GPL-2.0-only
import Listing
import Find
/-! # The disk of the specification: what is at a path, `1:/dir/a.txt`, on a machine with these FAT32 volumes, in the order of the firmware. A volume is a function from the number of a sector to its 512 bytes. -/
namespace Volumes
abbrev Volume := Nat → List UInt8
/-- up to the first `c`, and what is behind it, if there is one -/
def cut (c : UInt8) (t : Text) : Text × Option Text := (t.takeWhile (· != c), if c ∈ t then some ((t.dropWhile (· != c)).drop 1) else none)
def capital (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
def pad (n : Nat) (t : Text) : Text := t.map capital ++ List.replicate (n - t.length) 32
/-- A name as it stands on the disk: 1 to 8 visible characters, perhaps a dot and up to 3, no `\`, which `ls` uses for marks; in capitals, filled up with spaces. -/
def name (t : Text) : Option (List UInt8) :=
  let (a, b) := cut 46 t
  let ext := b.getD []
  if a ≠ [] ∧ a.length ≤ 8 ∧ ext.length ≤ 3 ∧ 46 ∉ ext ∧ t.all (fun b => 32 < b ∧ b < 127 ∧ b ≠ 92) then some (pad 8 a ++ pad 3 ext) else none
/-- The names between the `/`. -/
def names (t : Text) : Option (List (List UInt8)) := (t.splitOn 47).mapM name
/-- `1:` in front of a path: the number of the volume. Without it, 0. -/
def number : Text → Nat × Text
  | d :: 58 :: t => if 49 ≤ d ∧ d ≤ 57 then (d.toNat - 48, t) else (0, d :: 58 :: t)
  | t => (0, t)
/-- What a path means: the volume, counted from 0; a directory? (it ends in `/`); its names. A path without a number means something only if there is exactly one volume. -/
def meaning (volumes : Nat) (path : Text) : Option (Nat × Bool × List (List UInt8)) :=
  let (k, p) := number path
  let k := if k = 0 ∧ volumes = 1 then 1 else k
  if k = 0 ∨ volumes < k ∨ p = [] then none else
    let q := if p.head? = some 47 then p.tail else p      -- the first `/` may be there or not
    if p.getLast? = some 47 then (if q.dropLast = [] then some [] else names q.dropLast).map fun l => (k - 1, true, l)
    else (names q).map fun l => (k - 1, false, l)
/-- A line for each volume: `1:/ 60 MiB`. -/
def list (vs : List Volume) : Text := (vs.zipIdx 1).flatMap fun (D, k) => digits k ++ txt ":/ " ++ digits (Fat.total D / 2048) ++ txt " MiB" ++ [10]
/-- Each name of a path stands exactly once in its directory. Otherwise the path means nothing: which of two entries it is, nobody could see. -/
def once (D : Volume) (l : List (List UInt8)) : Bool := (List.range l.length).all fun i =>
  ((Dir.inside D (l.take i)).map fun es => (es.filter fun e => Dir.listed e ∧ e.take 11 = l.getD i []).length) = some 1
/-- What is at a path that `ls` or `cat` reads. With several volumes, or none, `/` is the list of them. -/
def look (vs : List Volume) : Disk := fun path =>
  if path = txt "/" ∧ vs.length ≠ 1 then some (list vs) else
    (meaning vs.length path).bind fun (k, directory, l) => vs[k]?.bind fun D => if once D l then (if directory then Dir.listing D l else Fat.file D l) else none
/-- **What is at a path.** At one that ends in `//` is all that is below this directory, for `find`; at `//` itself, with several volumes, or none, the list of them. `slow`: Find.lean. -/
def disk (vs : List Volume) (slow : Text → Nat → Bool) : Disk := fun path =>
  if 2 ≤ path.length ∧ path.drop (path.length - 2) = txt "//" then
    if path = txt "//" ∧ vs.length ≠ 1 then some (list vs) else (look vs path.dropLast).map fun _ => Find.all (look vs) (slow path) path.dropLast
  else look vs path
end Volumes
