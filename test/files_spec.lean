-- SPDX-License-Identifier: GPL-2.0-only
import Files
/-! lean --run files_spec.lean IMAGE PATH..: what the definitions of spec/Files.lean say of a disk image: is it sound, which clusters does it use, what is at each path. A test of the definitions, no proof. -/
open Files
def main (a : List String) : IO Unit := do
  let img ← IO.FS.readBinFile a.head!; let n := img.size / 512
  let D : Files.Disk := fun s => (img.extract (512 * s) (512 * s + 512)).toList ++ List.replicate (if s < n then 0 else 512) 0
  match Fat.vol (D 0) with
  | none => IO.println "no FAT32"
  | some V =>
    let l := uses D V V.top [V.root]; let b := D 0
    let fits := Fat.total D ≤ n ∧ V.table ≠ 0 ∧ Fat.le b 16 1 ≤ 2 ∧ Fat.le b 40 4 = 0
    IO.println s!"{if decide fits && l.any (fun l => decide l.Nodup) then "sound" else "not sound"} {l}"
    for p in a.tail! do
      let q := (p.splitOn "/").filterMap fun s => Volumes.name (s.toUTF8.toList)
      IO.println s!"{p}: {match tree D q with | none => "nothing" | some .dir => "directory" | some (.file b) => s!"{b.length} bytes, sum {b.foldl (fun (s : Nat) (x : UInt8) => s + x.toNat) 0}"}"
