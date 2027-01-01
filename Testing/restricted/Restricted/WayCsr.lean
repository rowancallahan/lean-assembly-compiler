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
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  csr_run

theorem exec_csrw_mtvec {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : _get_Mtvec_Mode (Mk_Mtvec (xval u.regs r.toFin)) = 0#2)
    (old : ∃ v, u.regs.get? .mtvec = some v) :
    execute (csrw 0x305#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mtvec (xval u.regs r.toFin) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  csr_eval
  all_goals rfl

theorem exec_csrw_medeleg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .medeleg = some v) :
    execute (csrw 0x302#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .medeleg 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  csr_eval
  all_goals rfl

theorem exec_csrw_mideleg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .mideleg = some v) :
    execute (csrw 0x303#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mideleg 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  csr_eval
  all_goals rfl

theorem exec_csrw_satp {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .satp = some v) :
    execute (csrw 0x180#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .satp 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  have arch := arch_s h.mstatus h.sxl
  csr_eval
  all_goals rfl

/-- Writing one field of a 64-bit word, seen at bit `i`. -/
theorem upd_bit (v : BitVec 64) (lo w : Nat) (y : BitVec w) (i : Nat) (h : i < 64) :
    (Sail.BitVec.updateSubrange' v lo w y).getLsbD i =
      if lo ≤ i ∧ i < lo + w then y.getLsbD (i - lo) else v.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.truncate_eq_setWidth, h, decide_true, Bool.true_and]
  by_cases a : i < lo
  · have c : ¬ (lo ≤ i ∧ i < lo + w) := by omega
    simp [a, c]
  by_cases b : i < lo + w
  · have c : lo ≤ i ∧ i < lo + w := by omega
    have d : i - lo < w := by omega
    have e : i - lo < 64 := by omega
    simp [a, c, d, e]
  · have c : ¬ (lo ≤ i ∧ i < lo + w) := by omega
    have d : ¬ i - lo < w := by omega
    simp [a, c, d, BitVec.getLsbD_of_ge y (i - lo) (by omega)]

theorem upd_elem (v : BitVec 64) (lo w : Nat) (y : BitVec w) (i : Nat) (h : i < 64) :
    (Sail.BitVec.updateSubrange' v lo w y)[i] =
      if lo ≤ i ∧ i < lo + w then y.getLsbD (i - lo) else v.getLsbD i := by
  rw [← BitVec.getLsbD_eq_getElem h]; exact upd_bit v lo w y i h

/-- what `csrw senvcfg, zero` keeps of the old value -/
def senvKeep : BitVec 64 := ~~~0x3000000FD#64
/-- what `csrw mie, r` with `r = 128` keeps of the old value, before it sets MTI -/
def mieKeep : BitVec 64 := ~~~0x2AAA#64

/-- the bits of `menvcfg` that no field names: a write keeps them. At start they must be 0. -/
def menvWpri : BitVec 64 := ~~~0xE0000003000000FD#64

/-- `csrw menvcfg, zero` leaves 0, whatever the named fields were -/
theorem exec_csrw_menvcfg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ o, u.regs.get? .menvcfg = some o ∧ o &&& menvWpri = 0#64) :
    execute (csrw 0x30a#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .menvcfg 0#64 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨o, ho, wpri⟩ := old
  have key : ∃ x, x = 0#64 ∧ execute (csrw 0x30a#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .menvcfg x } := by
    refine ⟨?x, ?zero, ?run⟩
    case run => csr_run
    case zero =>
      simp only [_update_MEnvcfg_PBMTE, _update_MEnvcfg_ADUE, _update_MEnvcfg_PMM,
        _update_MEnvcfg_STCE, _update_MEnvcfg_CBIE, _update_MEnvcfg_CBCFE, _update_MEnvcfg_CBZE,
        _update_MEnvcfg_SSE, _update_MEnvcfg_LPE, _update_MEnvcfg_FIOM, _get_MEnvcfg_PBMTE,
        _get_MEnvcfg_ADUE, _get_MEnvcfg_PMM, _get_MEnvcfg_STCE, _get_MEnvcfg_CBIE,
        _get_MEnvcfg_CBCFE, _get_MEnvcfg_CBZE, _get_MEnvcfg_SSE, _get_MEnvcfg_LPE,
        _get_MEnvcfg_FIOM, Mk_MEnvcfg, Sail.BitVec.updateSubrange]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have bit := congrArg (fun z => z.getLsbD i) wpri
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp (discharger := decide) [Sail.BitVec.extractLsb, upd_elem, upd_bit, menvWpri] at bit ⊢) <;>
        (try exact bit) <;> (try rfl)
  obtain ⟨x, rfl, e⟩ := key
  exact e

theorem exec_csrw_senvcfg {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .senvcfg = some v)
    (menv : ∃ v, u.regs.get? .menvcfg = some v) :
    ∃ x, (_get_SEnvcfg_SSE x = 0#1 ∧ _get_SEnvcfg_LPE x = 0#1 ∧
        ∀ o, u.regs.get? .senvcfg = some o → x = o &&& senvKeep) ∧ execute (csrw 0x10a#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .senvcfg x } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  obtain ⟨me, hme⟩ := menv
  refine ⟨?x, ?sse, ?run⟩
  case run => csr_run
  case sse =>
    refine ⟨?_, ?_, fun o ho => ?_⟩
    case refine_3 =>
      cases hv.symm.trans ho
      simp only [_update_SEnvcfg_PMM, _update_SEnvcfg_CBIE, _update_SEnvcfg_CBCFE,
        _update_SEnvcfg_CBZE, _update_SEnvcfg_SSE, _update_SEnvcfg_LPE, _update_SEnvcfg_FIOM,
        senvKeep, Sail.BitVec.updateSubrange]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp (discharger := decide) [Sail.BitVec.extractLsb, upd_elem, upd_bit]) <;> (try rfl)
    all_goals
      simp only [_get_SEnvcfg_SSE, _get_SEnvcfg_LPE, _update_SEnvcfg_PMM, _update_SEnvcfg_CBIE,
        _update_SEnvcfg_CBCFE, _update_SEnvcfg_CBZE, _update_SEnvcfg_SSE, _update_SEnvcfg_LPE,
        _update_SEnvcfg_FIOM]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this
      simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

theorem exec_csrw_mepc {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : (xval u.regs r.toFin).toNat % 2 = 0)
    (old : ∃ v, u.regs.get? .mepc = some v) :
    execute (csrw 0x341#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mepc (xval u.regs r.toFin) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  have e : legalize_xepc (xval u.regs r.toFin) = xval u.regs r.toFin := by
    unfold legalize_xepc
    rw [if_pos (by simp [hartSupports])]
    exact Proven.update0_even _ (by omega)
  csr_eval
  all_goals rfl

theorem exec_csrw_mcounteren {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64)
    (old : ∃ v, u.regs.get? .mcounteren = some v) :
    execute (csrw 0x306#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mcounteren 0#32 } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  csr_eval
  all_goals rfl

theorem exec_csrw_mie {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 128#64)
    (old : ∃ v, u.regs.get? .mie = some v) :
    ∃ x, execute (csrw 0x304#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mie x } ∧ _get_Minterrupts_MTI x = 1#1 ∧
        (u.regs.get? .mie = some 0#64 → x = 128#64) ∧
        ∀ o, u.regs.get? .mie = some o → x = (o &&& mieKeep) ||| 128#64 := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  obtain ⟨v, hv⟩ := old
  refine ⟨?x, ?run, ?mti, ?exact, fun o ho => ?val⟩
  case run => csr_run
  case val =>
    cases hv.symm.trans ho
    simp only [_update_Minterrupts_SSI, _update_Minterrupts_STI, _update_Minterrupts_SEI,
      _update_Minterrupts_MSI, _update_Minterrupts_MTI, _update_Minterrupts_MEI,
      _update_Minterrupts_LCOFI, mieKeep, Sail.BitVec.updateSubrange]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp (discharger := decide) [Sail.BitVec.extractLsb, _get_Minterrupts_SSI,
        _get_Minterrupts_STI, _get_Minterrupts_SEI, _get_Minterrupts_MSI, _get_Minterrupts_MTI,
        _get_Minterrupts_MEI, _get_Minterrupts_LCOFI, Mk_Minterrupts, upd_elem, upd_bit]) <;>
      (try rfl)
  case mti =>
    simp only [_get_Minterrupts_MTI, _update_Minterrupts_SSI, _update_Minterrupts_STI,
      _update_Minterrupts_SEI, _update_Minterrupts_MSI, _update_Minterrupts_MTI,
      _update_Minterrupts_MEI, _update_Minterrupts_LCOFI, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
  case exact =>
    intro z
    cases hv.symm.trans z
    rfl

/-- the bits of mstatus that no write, `mret` or `csrci` sets: all but SIE MIE SPIE MPIE SPP
VS MPP FS XS MPRV SUM MXR TVM TW TSR SPELP MPELP SD -/
def keptMask : BitVec 64 := 0x7FFFFDFFFF000055#64

/-- What the program's `mstatus` needs: M-mode fields clear, `SXL` as before. -/
structure Zeroed (old x : BitVec 64) : Prop where
  /-- exactly: every field that a write can set is 0, the rest is as before -/
  eq : x = old &&& keptMask
  mpp : _get_Mstatus_MPP x = 0#2
  mprv : _get_Mstatus_MPRV x = 0#1
  mie : _get_Mstatus_MIE x = 0#1
  fs : _get_Mstatus_FS x = 0#2
  vs : _get_Mstatus_VS x = 0#2
  sxl : _get_Mstatus_SXL x = _get_Mstatus_SXL old

theorem field_set (v : BitVec 64) (lo w : Nat) (y : BitVec w) (h : lo + w ≤ 64) :
    (Sail.BitVec.updateSubrange' v lo w y).extractLsb' lo w = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', upd_bit _ _ _ _ _ (by omega)]
  simp [hi, show lo ≤ lo + i by omega, show lo + i < lo + w by omega]

theorem field_past (v : BitVec 64) (lo w lo' w' : Nat) (y : BitVec w') (h : lo + w ≤ 64)
    (apart : lo + w ≤ lo' ∨ lo' + w' ≤ lo) :
    (Sail.BitVec.updateSubrange' v lo' w' y).extractLsb' lo w = v.extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', upd_bit _ _ _ _ _ (by omega)]
  rw [if_neg (by omega)]

theorem exec_csrw_mstatus {u : St} {m} (h : Mach u m) (r : BitVec 5) (hz : xval u.regs r.toFin = 0#64) :
    ∃ x, Zeroed m x ∧ execute (csrw 0x300#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .mstatus x } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  refine ⟨?x, ?z, ?run⟩
  case run => csr_run
  case z =>
    constructor
    case eq =>
      simp only [_update_Mstatus_SD, _update_Mstatus_SIE, _update_Mstatus_MIE,
        _update_Mstatus_SPIE, _update_Mstatus_MPIE, _update_Mstatus_SPP, _update_Mstatus_MPP,
        _update_Mstatus_VS, _update_Mstatus_FS, _update_Mstatus_XS, _update_Mstatus_MPRV,
        _update_Mstatus_SUM, _update_Mstatus_MXR, _update_Mstatus_TVM, _update_Mstatus_TW,
        _update_Mstatus_TSR, _update_Mstatus_SPELP, _update_Mstatus_MPELP, keptMask,
        _get_Mstatus_FS, _get_Mstatus_XS, _get_Mstatus_VS, Sail.BitVec.extractLsb,
        Sail.BitVec.updateSubrange]
      simp (discharger := decide) only [BitVec.extractLsb, field_set, field_past, Nat.reduceSub,
        Nat.reduceAdd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp (discharger := decide) [upd_elem, upd_bit]) <;> (try rfl)
    all_goals
      simp only [_get_Mstatus_MPP, _get_Mstatus_MPRV, _get_Mstatus_MIE, _get_Mstatus_FS, _get_Mstatus_VS,
        _get_Mstatus_SXL, _update_Mstatus_SD, _update_Mstatus_SIE, _update_Mstatus_MIE,
        _update_Mstatus_SPIE, _update_Mstatus_MPIE, _update_Mstatus_SPP, _update_Mstatus_MPP,
        _update_Mstatus_VS, _update_Mstatus_FS, _update_Mstatus_XS, _update_Mstatus_MPRV,
        _update_Mstatus_SUM, _update_Mstatus_MXR, _update_Mstatus_TVM, _update_Mstatus_TW,
        _update_Mstatus_TSR, _update_Mstatus_SPELP, _update_Mstatus_MPELP]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;>
        (simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange] at hi ⊢) <;>
        (try simp (discharger := decide) [upd_elem, upd_bit])

/-- What an unlocked `pmpaddr` keeps of the written value. -/
def pmpKeep (x : BitVec 64) : BitVec 64 := zero_extend (m := 64) (Sail.BitVec.extractLsb x 53 0)

theorem exec_csrw_pmpaddr0 {u : St} {m} (h : Mach u m) (r : BitVec 5)
    (v : Vector (BitVec 64) 64) (hv : u.regs.get? .pmpaddr_n = some v)
    (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
    (c0 : c[0] = 0#8) (c1 : c[1] = 0#8) :
    execute (csrw 0x3b0#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .pmpaddr_n (vectorUpdate v 0 (pmpKeep (xval u.regs r.toFin))) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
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
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  have w : ∀ a x : BitVec 64, pmpWriteAddr (pmpLocked c[1]!) (pmpTORLocked c[2]!) a x = pmpKeep x := by
    intro a x
    have e0 : c[1]! = 0#8 := by rw [← c0]; rfl
    have e1 : c[2]! = 0#8 := by rw [← c1]; rfl
    rw [e0, e1]; rfl
  csr_eval
  all_goals exact congrArg (fun z => EStateM.Result.ok (ExecutionResult.Retire_Success ())
    { u with regs := u.regs.insert .pmpaddr_n (vectorUpdate v 1 z) }) (w _ _)

theorem cfg_byte0 (c : BitVec 8) (h : pmpLocked c = false) (t : St) :
    pmpWriteCfg c 0#8 t = .ok 0#8 t := by
  unfold pmpWriteCfg; rw [h]; rfl

theorem cfg_byteF (c : BitVec 8) (h : pmpLocked c = false) (t : St) :
    pmpWriteCfg c 15#8 t = .ok 15#8 t := by
  unfold pmpWriteCfg; rw [h]; rfl

theorem get_upd (c : Vector (BitVec 8) 64) (i j : Nat) (x : BitVec 8) (ne : j ≠ i) :
    (vectorUpdate c j x)[i]! = c[i]! := by
  unfold vectorUpdate
  by_cases h : i < 64
  · rw [getElem!_pos _ i h, getElem!_pos _ i h]; exact Vector.getElem_set!_ne h ne
  · rw [getElem!_neg _ i h, getElem!_neg _ i h]

theorem get_int (c : Vector (BitVec 8) 64) (i : Int) : c[i]! = c[i.toNat]! := by rfl

/-- Eight PMP configuration bytes from `n` on, as one `csrw pmpcfg` leaves them. -/
def set8 (c : Vector (BitVec 8) 64) (n : Nat) (a b : BitVec 8) : Vector (BitVec 8) 64 :=
  vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate
    (vectorUpdate c (n+0) a) (n+1) b) (n+2) 0#8) (n+3) 0#8) (n+4) 0#8) (n+5) 0#8) (n+6) 0#8)
    (n+7) 0#8

theorem exec_csrw_pmpcfg0 {u : St} {m} (h : Mach u m) (r : BitVec 5)
    (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
    (free : ∀ i < 16, pmpLocked c[i]! = false) (hz : xval u.regs r.toFin = 0#64) :
    execute (csrw 0x3a0#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .pmpcfg_n (set8 c 0 0#8 0#8) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  have f0 := free 0 (by decide); have f1 := free 1 (by decide)
  have f2 := free 2 (by decide); have f3 := free 3 (by decide)
  have f4 := free 4 (by decide); have f5 := free 5 (by decide)
  have f6 := free 6 (by decide); have f7 := free 7 (by decide)
  have b0 : ∀ t, pmpWriteCfg c[0]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f0
  have b1 : ∀ t, pmpWriteCfg c[1]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f1
  have b2 : ∀ t, pmpWriteCfg c[2]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f2
  have b3 : ∀ t, pmpWriteCfg c[3]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f3
  have b4 : ∀ t, pmpWriteCfg c[4]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f4
  have b5 : ∀ t, pmpWriteCfg c[5]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f5
  have b6 : ∀ t, pmpWriteCfg c[6]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f6
  have b7 : ∀ t, pmpWriteCfg c[7]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f7
  unfold csrw
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits, LeanRV64D.Functions.architecture,
      LeanRV64D.Functions.pmpWriteCfg]
    [*, csrw_access, zreg_is, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not,
        Proven.xset, get_int, b0, b1, b2, b3, b4, b5, b6, b7, get_upd]
  all_goals (simp only [Proven.insert_insert_same]; rfl)

theorem exec_csrw_pmpcfg0_on {u : St} {m} (h : Mach u m) (r : BitVec 5)
    (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
    (free : ∀ i < 16, pmpLocked c[i]! = false) (hz : xval u.regs r.toFin = 0x0F00#64) :
    execute (csrw 0x3a0#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .pmpcfg_n (set8 c 0 0#8 15#8) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  have f0 := free 0 (by decide); have f1 := free 1 (by decide)
  have f2 := free 2 (by decide); have f3 := free 3 (by decide)
  have f4 := free 4 (by decide); have f5 := free 5 (by decide)
  have f6 := free 6 (by decide); have f7 := free 7 (by decide)
  have b0 : ∀ t, pmpWriteCfg c[0]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f0
  have b1 : ∀ t, pmpWriteCfg c[1]! 15#8 t = .ok 15#8 t := cfg_byteF _ f1
  have b2 : ∀ t, pmpWriteCfg c[2]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f2
  have b3 : ∀ t, pmpWriteCfg c[3]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f3
  have b4 : ∀ t, pmpWriteCfg c[4]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f4
  have b5 : ∀ t, pmpWriteCfg c[5]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f5
  have b6 : ∀ t, pmpWriteCfg c[6]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f6
  have b7 : ∀ t, pmpWriteCfg c[7]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f7
  unfold csrw
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits, LeanRV64D.Functions.architecture,
      LeanRV64D.Functions.pmpWriteCfg]
    [*, csrw_access, zreg_is, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not,
        Proven.xset, get_int, b0, b1, b2, b3, b4, b5, b6, b7, get_upd]
  all_goals (simp only [Proven.insert_insert_same]; rfl)

theorem exec_csrw_pmpcfg2 {u : St} {m} (h : Mach u m) (r : BitVec 5)
    (c : Vector (BitVec 8) 64) (hc : u.regs.get? .pmpcfg_n = some c)
    (free : ∀ i < 16, pmpLocked c[i]! = false) (hz : xval u.regs r.toFin = 0#64) :
    execute (csrw 0x3a2#12 r) u = .ok (.Retire_Success ())
      { u with regs := u.regs.insert .pmpcfg_n (set8 c 8 0#8 0#8) } := by
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus
  have hx := h.xs
  have f0 := free 8 (by decide); have f1 := free 9 (by decide)
  have f2 := free 10 (by decide); have f3 := free 11 (by decide)
  have f4 := free 12 (by decide); have f5 := free 13 (by decide)
  have f6 := free 14 (by decide); have f7 := free 15 (by decide)
  have b0 : ∀ t, pmpWriteCfg c[8]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f0
  have b1 : ∀ t, pmpWriteCfg c[9]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f1
  have b2 : ∀ t, pmpWriteCfg c[10]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f2
  have b3 : ∀ t, pmpWriteCfg c[11]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f3
  have b4 : ∀ t, pmpWriteCfg c[12]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f4
  have b5 : ∀ t, pmpWriteCfg c[13]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f5
  have b6 : ∀ t, pmpWriteCfg c[14]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f6
  have b7 : ∀ t, pmpWriteCfg c[15]! 0#8 t = .ok 0#8 t := cfg_byte0 _ f7
  unfold csrw
  sail_eval frozen[LeanRV64D.Functions.rX_bits, LeanRV64D.Functions.wX_bits, LeanRV64D.Functions.architecture,
      LeanRV64D.Functions.pmpWriteCfg]
    [*, csrw_access, zreg_is, Proven.rX_bits_ok, Proven.wX_bits_ok, hartSupports, Functions.not,
        Proven.xset, get_int, b0, b1, b2, b3, b4, b5, b6, b7, get_upd]
  all_goals (simp only [Proven.insert_insert_same]; rfl)

theorem get_upd_same (c : Vector (BitVec 8) 64) (j : Nat) (x : BitVec 8) (h : j < 64) :
    (vectorUpdate c j x)[j]! = x := by
  unfold vectorUpdate
  rw [getElem!_pos _ j h]
  simp [h]

end Restricted
