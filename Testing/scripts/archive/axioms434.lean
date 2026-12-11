/- lean-4.34 (Lean 4.34.1): the axioms of the machine-independent and ARM top theorems (the RISC-V instances need the
RISC-V Sail model). Written for the lean-4.34 branch (Testing/notes/archive/BRANCHES.md); not run by any gate now.
usage: lake build Chain434 && lake env lean Testing/scripts/axioms434.lean -/
import Nano.Main.TopOn
import Nano.Main.ArmTop
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
#print axioms NanoMain.C_correct_on
#print axioms NanoMain.C_runs_on
#print axioms NanoMain.C_correct_arm
#print axioms NanoMain.C_runs_arm
#print axioms Cert.sem_C
#print axioms SrcGen.link_pc
#print axioms NanoMain.C_correct_rv2arm
#print axioms NanoMain.C_runs_rv2arm
