/- `csrw` in Machine mode, general register value. -/
import Restricted.WayStep
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval)

/-- `csrw csr, r`, the word `csrrw x0, csr, r`. -/
def csrw (csr : BitVec 12) (r : BitVec 5) : instruction :=
  .Make_instruction_C (.CSRReg (csr, .Regidx r, .Regidx 0#5, .CSRRW))

theorem csrw_access (b : Bool) : csr_access_type .CSRRW true b = .CSRWrite := by
  cases b <;> rfl

theorem zreg_is : ((regidx.Regidx 0#5) == zreg) = true := by rfl

macro "csr_run" : tactic => `(tactic| (
  unfold csrw
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits]
    [*, csrw_access, zreg_is, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not, Proven.xset]
  all_goals rfl))

theorem exec_csrw_mscratch {u : St} {m} (h : Mach u m) (r : BitVec 5) :
    execute (csrw 0x340#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mscratch (xval u.regs r.toFin) } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  csr_run

end Restricted
