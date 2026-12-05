/- `xval_insert_xk` for k = 25-31 (split from Regs so the four groups build in parallel). -/
import Nano.Base.Riscv.Steps.RegsDef
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option linter.unusedSimpArgs false

namespace Proven

theorem xval_insert_x25 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x25 v) j = if j = 25 then v else xval m j := by xval_insert_tac
theorem xval_insert_x26 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x26 v) j = if j = 26 then v else xval m j := by xval_insert_tac
theorem xval_insert_x27 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x27 v) j = if j = 27 then v else xval m j := by xval_insert_tac
theorem xval_insert_x28 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x28 v) j = if j = 28 then v else xval m j := by xval_insert_tac
theorem xval_insert_x29 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x29 v) j = if j = 29 then v else xval m j := by xval_insert_tac
theorem xval_insert_x30 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x30 v) j = if j = 30 then v else xval m j := by xval_insert_tac
theorem xval_insert_x31 {m : Regs} {v : BitVec 64} (j : Fin 32) :
    xval (m.insert .x31 v) j = if j = 31 then v else xval m j := by xval_insert_tac

end Proven
