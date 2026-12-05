/- `xval_insert_xk` for k = 9-16 (split from Regs so the four groups build in parallel). -/
import Nano.Base.Riscv.Steps.RegsDef
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace Proven

theorem xval_insert_x9 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x9 v) j = if j = 9 then v else xval m j := by xval_insert_tac
theorem xval_insert_x10 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x10 v) j = if j = 10 then v else xval m j := by xval_insert_tac
theorem xval_insert_x11 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x11 v) j = if j = 11 then v else xval m j := by xval_insert_tac
theorem xval_insert_x12 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x12 v) j = if j = 12 then v else xval m j := by xval_insert_tac
theorem xval_insert_x13 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x13 v) j = if j = 13 then v else xval m j := by xval_insert_tac
theorem xval_insert_x14 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x14 v) j = if j = 14 then v else xval m j := by xval_insert_tac
theorem xval_insert_x15 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x15 v) j = if j = 15 then v else xval m j := by xval_insert_tac
theorem xval_insert_x16 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x16 v) j = if j = 16 then v else xval m j := by xval_insert_tac

end Proven
