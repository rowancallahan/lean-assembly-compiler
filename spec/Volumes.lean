-- SPDX-License-Identifier: GPL-2.0-only
import Listing
import Find
/-! # The disk of the specification: what is at a path, `1:/dir/a.txt`, on a machine with these FAT32 volumes, in the order of the firmware. -/
namespace Volumes
/-- `sector n`: the 512 bytes of sector `n`. The rest is what the firmware says of it: could the first sector be read, how long are its sectors, how many has it? -/
structure Volume where
  sector : Nat → List UInt8
  reads : Bool
  bytes : Nat
  has : Nat
/-- Why a volume is not opened. A disk can say what it likes; it must not get further than this. -/
def refused (D : Volume) : Option Text :=
  if D.reads = false then some (txt "its first sector cannot be read")
  else if D.bytes ≠ 512 ∨ Fat.le (D.sector 0) 11 2 ≠ 512 then some (txt "its sectors are not 512 bytes long")
  else if D.has < Fat.total D.sector then some (txt "it claims more sectors than it has") else none
/-- exactly one volume, and it is opened: then its paths need no number -/
def alone (vs : List Volume) : Bool := match vs with | [D] => (refused D).isNone | _ => false
/-- up to the first `c`, and what is behind it, if there is one -/
def cut (c : UInt8) (t : Text) : Text × Option Text := (t.takeWhile (· != c), if c ∈ t then some ((t.dropWhile (· != c)).drop 1) else none)
def capital (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
def pad (n : Nat) (t : Text) : Text := t ++ List.replicate (n - t.length) 32
/-- `\x9a`, typed as these four letters: the byte of a name that `ls` shows so. Only as `ls` writes it: `\x41` and `\x9A` are none. -/
def mark (m : Text) : Option UInt8 := ((List.range 256).map (·.toUInt8)).find? (Dir.byteText · = m)
/-- Typed letters, and the bytes on the disk that they stand for: a mark for its byte, another one for itself, in capitals, if `ls` shows it so. A `\` that begins no mark: none. So each byte has one spelling, but for small letters. -/
def letters : Text → Option (List UInt8)
  | [] => some []
  | 92 :: x :: a :: b :: t => (mark [92, x, a, b]).bind fun c => (letters t).map (c :: ·)
  | b :: t => if Dir.byteText (capital b) = [capital b] then (letters t).map (capital b :: ·) else none
/-- A name as it stands on the disk: 1 to 8 bytes, perhaps a dot and up to 3, filled up with spaces. The path is cut at `:` and `/`, and the name at its dot, before a mark becomes a byte: so a byte that was typed as a mark never separates anything. -/
def name (t : Text) : Option (List UInt8) :=
  let (a, b) := cut 46 t
  if a = [] ∨ 46 ∈ b.getD [] then none else
    (letters a).bind fun a => (letters (b.getD [])).bind fun ext => if a.length ≤ 8 ∧ ext.length ≤ 3 then some (pad 8 a ++ pad 3 ext) else none
/-- The names between the `/`. -/
def names (t : Text) : Option (List (List UInt8)) := (t.splitOn 47).mapM name
/-- `12:` in front of a path: the number of the volume, up to three digits, the first not 0. Without it, 0. -/
def number (t : Text) : Nat × Text :=
  let (a, b) := cut 58 t
  if a ≠ [] ∧ a.length ≤ 3 ∧ a.head? ≠ some 48 ∧ a.all (fun d => 48 ≤ d ∧ d ≤ 57) ∧ b.isSome then (a.foldl (fun n d => 10 * n + (d.toNat - 48)) 0, b.getD []) else (0, t)
/-- What a path means: the volume, counted from 0; a directory? (it ends in `/`); its names. A path without a number means something only if there is exactly one volume. -/
def meaning (volumes : Nat) (path : Text) : Option (Nat × Bool × List (List UInt8)) :=
  let (k, p) := number path
  let k := if k = 0 ∧ volumes = 1 then 1 else k
  if k = 0 ∨ min 254 volumes < k ∨ p = [] then none else
    let q := if p.head? = some 47 then p.tail else p      -- the first `/` may be there or not
    if p.getLast? = some 47 then (if q.dropLast = [] then some [] else names q.dropLast).map fun l => (k - 1, true, l)
    else (names q).map fun l => (k - 1, false, l)
def state (D : Volume) : Text := match refused D with | none => digits (Fat.total D.sector / 2048) ++ txt " MiB" | some why => txt "not opened: " ++ why
/-- A line for each volume: `1:/ 60 MiB`. Only 254 have a number; if there are more, the last line says so. -/
def list (vs : List Volume) : Text :=
  ((vs.take 254).zipIdx 1).flatMap (fun (D, k) => digits k ++ txt ":/ " ++ state D ++ [10]) ++ if 254 < vs.length then txt "more volumes, without a number\n" else []
/-- Each name of a path stands exactly once in its directory. Otherwise the path means nothing: which of two entries it is, nobody could see. -/
def once (D : Nat → List UInt8) (l : List (List UInt8)) : Bool := (List.range l.length).all fun i =>
  ((Dir.inside D (l.take i)).map fun es => (es.filter fun e => Dir.listed e ∧ e.take 11 = l.getD i []).length) = some 1
/-- What is at a path that `ls` or `cat` reads. `/` is the list of the volumes, unless there is only one, and it is opened. -/
def look (vs : List Volume) : Disk := fun path =>
  if path = txt "/" ∧ alone vs = false then some (list vs) else
    (meaning vs.length path).bind fun (k, directory, l) => vs[k]?.bind fun D =>
      if refused D = none ∧ once D.sector l then (if directory then Dir.listing D.sector l else Fat.file D.sector l) else none
/-- **What is at a path.** At one that ends in `//` is all that is below this directory, for `find`; at `//` itself the list of the volumes, where `/` is that. `lost`: at these paths nothing is found, because a sector could not be read, or it took too long. `slow`: Find.lean. -/
def disk (vs : List Volume) (lost : Text → Bool) (slow : Text → Nat → Bool) : Disk := fun path =>
  if lost path then none else
  if 2 ≤ path.length ∧ path.drop (path.length - 2) = txt "//" then
    if path = txt "//" ∧ alone vs = false then some (list vs) else (look vs path.dropLast).map fun _ => Find.all (look vs) (slow path) path.dropLast
  else look vs path
end Volumes
