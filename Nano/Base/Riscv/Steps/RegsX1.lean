/- `xval_insert_xk` for k = 1-8 (split from Regs so the four groups build in parallel). -/
import Nano.Base.Riscv.Steps.RegsDef
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace Proven

theorem xval_insert_x1 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x1 v) j = if j = 1 then v else xval m j := by xval_insert_tac
theorem xval_insert_x2 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x2 v) j = if j = 2 then v else xval m j := by xval_insert_tac
theorem xval_insert_x3 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x3 v) j = if j = 3 then v else xval m j := by xval_insert_tac
theorem xval_insert_x4 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x4 v) j = if j = 4 then v else xval m j := by xval_insert_tac
theorem xval_insert_x5 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x5 v) j = if j = 5 then v else xval m j := by xval_insert_tac
theorem xval_insert_x6 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x6 v) j = if j = 6 then v else xval m j := by xval_insert_tac
theorem xval_insert_x7 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x7 v) j = if j = 7 then v else xval m j := by xval_insert_tac
theorem xval_insert_x8 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x8 v) j = if j = 8 then v else xval m j := by xval_insert_tac

end Proven
