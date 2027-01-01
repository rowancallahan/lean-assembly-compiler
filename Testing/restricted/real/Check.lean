/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- check DIR blkInit blkIo putn queue queueEnd blockbuf : every driver call dumped in DIR. -/
import Lines
open Real

def readDump (dir : String) (i : Nat) : IO Dump := do
  let regs := (← IO.FS.lines s!"{dir}/regs{i}").toList.filterMap fun l =>
    match l.splitOn " " with
    | [n, v] => v.toNat?.map fun v => (n, v)
    | _ => none
  let get (n : String) : IO UInt64 := match regs.lookup n with
    | some v => pure v.toUInt64
    | none => throw (IO.userError s!"no register {n} in {dir}")
  let x ← xnames.mapM get
  let pc ← get "pc"
  let csr := (regs.filter fun p => !(xnames.contains p.1 || p.1 == "pc")).map fun p => (p.1, p.2.toUInt64)
  let ram ← IO.FS.readBinFile s!"{dir}/ram{i}"
  unless ram.size == 0x2000000 do throw (IO.userError s!"ram of {dir}: {ram.size} bytes")
  return ⟨x.toArray, pc, csr, ram, ← IO.FS.readBinFile s!"{dir}/disk{i}", ← IO.FS.readBinFile s!"{dir}/out{i}"⟩

def main (args : List String) : IO UInt32 := do
  let dir :: nums := args | throw (IO.userError "check DIR blkInit blkIo putn queue queueEnd blockbuf")
  let [i, io, put, q, qe, bb] := nums.map String.toNat! | throw (IO.userError "six addresses")
  let p : Places := ⟨i, io, put, q, qe, bb⟩
  let mut k := 0
  let mut bad : List String := []
  let mut clockMoved := 0
  let mut kinds : List String := []
  while ← (System.FilePath.mk s!"{dir}/{k}").pathExists do
    let d := s!"{dir}/{k}"
    let call := (← IO.FS.readFile s!"{d}/call").trimAscii.toString
    let a ← readDump d 0
    let b ← readDump d 1
    let what := if call == "blk_io" then s!"blk_io {if a.reg 10 == 0 then "read" else "write"} block {a.reg 11} -> a0 = {b.reg 10}"
      else if call == "putn" then s!"putn {a.reg 11} bytes" else call
    kinds := kinds ++ [what]
    for (line, ok) in lines p call a b do
      unless ok do bad := bad ++ [s!"call {k} ({what}): {line}"]
    unless keptClock a b do clockMoved := clockMoved + 1
    k := k + 1
  if k == 0 then throw (IO.userError "no call was dumped")
  IO.println s!"{k} calls: {kinds}"
  IO.println s!"clock registers changed in {clockMoved} of {k} calls"
  for l in bad do IO.println s!"FAIL {l}"
  return if bad.isEmpty then 0 else 1
