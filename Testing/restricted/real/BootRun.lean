/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `BOOTDIRS="DIR.." lake -f lakefile-link.toml env lean real/BootRun.lean`: the lines of `bootLines` that
are false of each dump DIR (regs0 ram0 disk0 out0), and the registers in which each differs from the
first (`TwoStarts` asks that none does). -/
import Boot
open Real

def readBoot (dir : String) : IO (Dump × List (String × Nat)) := do
  let regs := (← IO.FS.lines s!"{dir}/regs0").toList.filterMap fun l =>
    match l.splitOn " " with
    | [n, v] => v.toNat?.map fun v => (n, v)
    | _ => none
  let get (n : String) : IO UInt64 := match regs.lookup n with
    | some v => pure v.toUInt64
    | none => throw (IO.userError s!"no register {n} in {dir}")
  let x ← xnames.mapM get
  let csr := (regs.filter fun p => !(xnames.contains p.1 || p.1 == "pc")).map fun p => (p.1, p.2.toUInt64)
  let ram ← IO.FS.readBinFile s!"{dir}/ram0"
  unless ram.size == 0x2000000 do throw (IO.userError s!"ram of {dir}: {ram.size} bytes")
  return (⟨x.toArray, ← get "pc", csr, ram, ← IO.FS.readBinFile s!"{dir}/disk0",
    ← IO.FS.readBinFile s!"{dir}/out0"⟩, regs)

def bootRun : IO Unit := do
  let dirs := ((← IO.getEnv "BOOTDIRS").getD "").splitOn " " |>.filter (· != "")
  if dirs.isEmpty then throw (IO.userError "no dump named")
  let mut first : Option (List (String × Nat)) := none
  for dir in dirs do
    let (d, regs) ← readBoot dir
    let bad := (bootLines d).filter (!·.2)
    IO.println s!"{dir}: {(bootLines d).length} lines, {bad.length} false"
    for (line, _) in bad do IO.println s!"FAIL {line}"
    match first with
    | none => first := some regs
    | some f =>
      unless f.map (·.1) == regs.map (·.1) do throw (IO.userError "not the same registers")
      let differ := (f.zip regs).filterMap fun (a, b) => if a.2 == b.2 then none else some a.1
      IO.println s!"registers that differ from the first: {differ}"

#eval bootRun
