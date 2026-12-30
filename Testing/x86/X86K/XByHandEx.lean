/- X86K/XByHandEx: the example routines (Nano/Tests/ByHand) on x86-64: the translator takes every instruction of them; and their axioms. -/
import X86K.XByHand
import Nano.Tests.ByHand.Swap
import Nano.Tests.ByHand.Own
import Nano.Tests.ByHand.App
namespace X86K
open JT NanoMain
/-- the instructions of a routine at word 1000 of 2000 that the translator refuses (`C.e140` gives a block's length, 0 for none) -/
def refused (e : ByHand) : List Nat := (e.code 1000).zipIdx.filterMap fun (j, i) =>
  if C.e140 2000 (1000 + i).toUInt64 (jk j) (jA j) (jB j) (jC j) (jop j) == 0 then some i else none
example : refused ByHandSwap.swap01 = [] := by decide +kernel
example : refused ByHandOwn.dot2 = [] := by decide +kernel
example : refused ByHandApp.app2 = [] := by decide +kernel
end X86K
#print axioms X86K.with_correct_x86K
#print axioms X86K.with_runs_x86K
#print axioms X86K.none_x86
