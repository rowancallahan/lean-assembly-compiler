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

theorem arch_s {t : St} {m : BitVec 64} (h : t.regs.get? .mstatus = some m)
    (sx : _get_Mstatus_SXL m = 2#2) : architecture .Supervisor t = .ok .RV64 t := by
  unfold architecture
  have e : architecture_bits_backwards (_get_Mstatus_SXL m) t = .ok .RV64 t := by rw [sx]; rfl
  simp [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, h,
    pure, EStateM.pure, e]

macro "csr_eval" : tactic => `(tactic| (
  unfold csrw
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits, LeanRV64D.Functions.architecture]
    [*, csrw_access, zreg_is, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not, Proven.xset]))

macro "csr_run" : tactic => `(tactic| (
  csr_eval
  all_goals rfl))

theorem exec_csrw_mscratch {u : St} {m} (h : Mach u m) (r : BitVec 5) :
    execute (csrw 0x340#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mscratch (xval u.regs r.toFin) } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  csr_run

theorem exec_csrw_mtvec {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : _get_Mtvec_Mode (Mk_Mtvec (xval u.regs r.toFin)) = 0#2)
    (old : ∃ v, u.regs.get? .mtvec = some v) :
    ∃ x, execute (csrw 0x305#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mtvec x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_medeleg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .medeleg = some v) :
    ∃ x, execute (csrw 0x302#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .medeleg x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_mideleg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .mideleg = some v) :
    ∃ x, execute (csrw 0x303#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mideleg x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_satp {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .satp = some v) :
    ∃ x, execute (csrw 0x180#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .satp x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  have arch := arch_s h.mstatus h.sxl
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_senvcfg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .senvcfg = some v)
    (menv : ∃ v, u.regs.get? .menvcfg = some v) :
    ∃ x, execute (csrw 0x10a#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .senvcfg x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  obtain ⟨me, hme⟩ := menv
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_mepc {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : (xval u.regs r.toFin).toNat % 4 = 0)
    (old : ∃ v, u.regs.get? .mepc = some v) :
    ∃ x, execute (csrw 0x341#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mepc x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_mcounteren {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .mcounteren = some v) :
    ∃ x, execute (csrw 0x306#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mcounteren x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_mie {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 128#64)
    (old : ∃ v, u.regs.get? .mie = some v) :
    ∃ x, execute (csrw 0x304#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mie x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run⟩
  case run => csr_run

theorem exec_csrw_mstatus {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64) :
    ∃ x, execute (csrw 0x300#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mstatus x } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  refine ⟨?x, ?run⟩
  case run => csr_run

/-- What an unlocked `pmpaddr` keeps of the written value. -/
def pmpKeep (x : BitVec 64) : BitVec 64 := zero_extend (m := 64) (Sail.BitVec.extractLsb x 53 0)

theorem exec_csrw_pmpaddr0 {u : St} {m} (h : Mach u m) (r : BitVec 5)
    (v : Vector (BitVec 64) 64) (hv : u.regs.get? .pmpaddr_n = some v)
    (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
    (c0 : c[0] = 0#8) (c1 : c[1] = 0#8) :
    execute (csrw 0x3b0#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .pmpaddr_n (vectorUpdate v 0 (pmpKeep (xval u.regs r.toFin))) } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  have w : ∀ a x : BitVec 64, pmpWriteAddr (pmpLocked c[0]!) (pmpTORLocked c[1]!) a x = pmpKeep x := by
    intro a x
    have e0 : c[0]! = 0#8 := by rw [← c0]; rfl
    have e1 : c[1]! = 0#8 := by rw [← c1]; rfl
    rw [e0, e1]; rfl
  csr_eval
  all_goals exact congrArg (fun z => EStateM.Result.ok (ExecutionResult.Retire_Success ())
    { u with regs := u.regs.insert .pmpaddr_n (vectorUpdate v 0 z) }) (w _ _)

theorem exec_csrw_pmpaddr1 {u : St} {m} (h : Mach u m) (r : BitVec 5)
    (v : Vector (BitVec 64) 64) (hv : u.regs.get? .pmpaddr_n = some v)
    (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
    (c0 : c[1] = 0#8) (c1 : c[2] = 0#8) :
    execute (csrw 0x3b1#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .pmpaddr_n (vectorUpdate v 1 (pmpKeep (xval u.regs r.toFin))) } := by
  have := h.priv; have := h.misa; have := h.mstatus
  have hx := h.xs
  have w : ∀ a x : BitVec 64, pmpWriteAddr (pmpLocked c[1]!) (pmpTORLocked c[2]!) a x = pmpKeep x := by
    intro a x
    have e0 : c[1]! = 0#8 := by rw [← c0]; rfl
    have e1 : c[2]! = 0#8 := by rw [← c1]; rfl
    rw [e0, e1]; rfl
  csr_eval
  all_goals exact congrArg (fun z => EStateM.Result.ok (ExecutionResult.Retire_Success ())
    { u with regs := u.regs.insert .pmpaddr_n (vectorUpdate v 1 z) }) (w _ _)

end Restricted
