/- gen_selfin_S.lean: print `Cert.CapFree.S` for Nano/Tests/SelfInQuiet.lean (the push-free defs of C's source whose
callees are all in the list). G5 (`calls_S`): every callee of a def j in the list is earlier, so one forward pass gives the
largest such list.  usage: lake env lean Testing/nano/v2self/cert/gen_selfin_S.lean -/
import Nano.Tests.SelfInCapFree
import Nano.SelfHost.Cert.PC
open Cert.CapFree

def selfinS : List Nat := Id.run do
  let mut s : List Nat := []
  for j in [0:Cert.PC.all.length] do
    match Cert.PC.all[j]? with
    | some d => if nf s d.body then s := s ++ [j]
    | none => pure ()
  return s

#eval IO.println s!"{selfinS.length} {selfinS}"
