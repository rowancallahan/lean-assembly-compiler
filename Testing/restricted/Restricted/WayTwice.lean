/- The whole trip on a concrete state, and two trips one after the other: the premises can be met.
The program does nothing: with slice 0 the timer stops it before its first instruction. -/
import Restricted.WayAgain
import Restricted.WayWitness
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted
open Proven (xval)

/-- One trip: down, the step that leaves User mode, and up. -/
def Trip (s z : St) : Prop :=
  ∃ t w, Steps 78 s t ∧ t.regs.get? .cur_privilege = some .User ∧ StepTo t w ∧
    w.regs.get? .cur_privilege = some .Machine ∧ Steps 58 w z ∧
    z.regs.get? .cur_privilege = some .Machine

theorem one_trip [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {s : St} {a : A}
    {B : Nat} {P lo hi pc0 : BitVec 64} {v : Fin 32 → BitVec 64} (m : MStart s a B P lo hi pc0 v)
    (slice : a.x 13 = 0#64) (ra : (a.x 1).toNat % 4 = 0) :
    ∃ z a', Trip s z ∧ Rep z a' ∧ (∀ i < 64, a'.cfg[i]! = 0#8) ∧
      _get_Mstatus_MPP a'.m ≠ 2#2 := by
  obtain ⟨t, down, box, _, _, entered, rest⟩ := box_trip m ra
  have al := m.base.align
  have top := m.base.top
  have len := length_box
  obtain ⟨w, step, mach⟩ := entered.timer al (by omega) slice
  obtain ⟨z, a', up, rz, _, _, _, _, _, priv, off, mpp, _⟩ :=
    rest 0 t w (.nil box.user) step (by rw [mach]; simp)
  exact ⟨z, a', ⟨t, w, down, box.user, step, mach, up, priv⟩, rz, off, mpp⟩

/-- The caller's registers for the witness: those of `startState`, with slice 0. -/
def callX : Fin 32 → BitVec 64 := upd startA.x 13 0#64

theorem call_start {z : St} {a' : A} (r : Rep z a') (off : ∀ i < 64, a'.cfg[i]! = 0#8)
    (mpp : _get_Mstatus_MPP a'.m ≠ 2#2) :
    MStart (called z callX 0x80000000 startMem)
      { a' with pc := BitVec.ofNat 64 0x80000000, x := callX, mem := startMem } 0x80000000
      0x80001000#64 0x80002000#64 0x80003000#64 0x80002000#64 (fun _ => 0#64) := by
  have w := start_witness
  have reg : ∀ j : Fin 32, j ≠ 13 → callX j = startA.x j := fun j h => by
    unfold callX upd; rw [if_neg (by simp [h])]
  exact next_trip r off mpp (by rw [reg 0 (by decide), x_start]; rfl) w.base w.code w.area
    (by rw [reg 10 (by decide)]; exact w.a0) (by rw [reg 11 (by decide)]; exact w.a1)
    (by rw [reg 12 (by decide)]; exact w.a2) w.lo4 w.hi4 w.lt w.hi32 w.codeOut w.word w.pc02
    w.words w.v0 w.away.1 w.away.2.1

theorem call_trip [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {z : St} {a' : A}
    (r : Rep z a') (off : ∀ i < 64, a'.cfg[i]! = 0#8) (mpp : _get_Mstatus_MPP a'.m ≠ 2#2) :
    ∃ z' a'', Trip (called z callX 0x80000000 startMem) z' ∧ Rep z' a'' ∧
      (∀ i < 64, a''.cfg[i]! = 0#8) ∧ _get_Mstatus_MPP a''.m ≠ 2#2 := by
  refine one_trip (call_start r off mpp) ?_ ?_
  · show callX 13 = 0#64
    unfold callX upd; rw [if_pos (by decide)]
  · show (callX 1).toNat % 4 = 0
    unfold callX upd; rw [if_neg (by decide), x_start]; rfl

/-- Two programs in a row on one machine: go down, be stopped, come back, set the registers and the
memory again, go down, be stopped, come back. -/
theorem two_trips [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∃ z1 z2, Trip (called startState callX 0x80000000 startMem) z1 ∧
      Trip (called z1 callX 0x80000000 startMem) z2 := by
  obtain ⟨z1, a1, t1, r1, off1, mpp1⟩ :=
    call_trip start_rep start_witness.off (by decide)
  obtain ⟨z2, _, t2, _⟩ := call_trip r1 off1 mpp1
  exact ⟨z1, z2, t1, t2⟩

/- Planted mistakes for the whole trip, each shown false. -/

/-- The first trip of the witness, with what its end holds. -/
theorem first_trip [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∃ z a', Trip (called startState callX 0x80000000 startMem) z ∧ Rep z a' ∧
      (∀ i < 64, a'.cfg[i]! = 0#8) ∧ _get_Mstatus_MPP a'.m ≠ 2#2 :=
  call_trip start_rep start_witness.off (by decide)

/-- WRONG: the box is still open after the trip (entry 1 as `down` set it). -/
theorem planted_left_open [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ¬ (∀ z, Trip (called startState callX 0x80000000 startMem) z →
      ∃ c, z.regs.get? .pmpcfg_n = some c ∧ c[1]! = 15#8) := by
  intro wrong
  obtain ⟨z, a', trip, r, off, _⟩ := first_trip
  obtain ⟨c, hc, open_⟩ := wrong z trip
  cases r.1.cfg.symm.trans hc
  exact absurd ((off 1 (by decide)).symm.trans open_) (by decide)

/-- WRONG: the caller gets interrupts back on. -/
theorem planted_interrupts_on [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ¬ (∀ z, Trip (called startState callX 0x80000000 startMem) z →
      ∃ m, z.regs.get? .mstatus = some m ∧ _get_Mstatus_MIE m = 1#1) := by
  intro wrong
  obtain ⟨z, a', trip, r, _⟩ := first_trip
  obtain ⟨m, hm, on⟩ := wrong z trip
  cases r.1.mach.mstatus.symm.trans hm
  exact absurd (r.1.mach.mie0.symm.trans on) (by decide)

end Restricted
