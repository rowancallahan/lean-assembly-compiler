/- `xval_insert_xk` for k = 17-24 (split from Regs so the four groups build in parallel). -/
import Nano.Base.Riscv.Steps.RegsDef
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace Proven

theorem xval_insert_x17 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x17 v) j = if j = 17 then v else xval m j := by xval_insert_tac
theorem xval_insert_x18 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x18 v) j = if j = 18 then v else xval m j := by xval_insert_tac
theorem xval_insert_x19 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x19 v) j = if j = 19 then v else xval m j := by xval_insert_tac
theorem xval_insert_x20 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x20 v) j = if j = 20 then v else xval m j := by xval_insert_tac
theorem xval_insert_x21 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x21 v) j = if j = 21 then v else xval m j := by xval_insert_tac
theorem xval_insert_x22 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x22 v) j = if j = 22 then v else xval m j := by xval_insert_tac
theorem xval_insert_x23 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x23 v) j = if j = 23 then v else xval m j := by xval_insert_tac
theorem xval_insert_x24 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x24 v) j = if j = 24 then v else xval m j := by xval_insert_tac

end Proven
