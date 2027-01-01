/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The image of the linked system, and a start state that meets `Boot`: the claim is not empty. -/
import Restricted.Kernel
import Restricted.KernelImage
import Restricted.WayWitness

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open LeanRV64D LeanRV64D.Functions Sail Box

def textBytes : List (BitVec 8) := bytes4 kernelText

def image : Image :=
  { start := at_start, run := at_run, decide := at_decide, decideEnd := at_decideEnd,
    blkInit := at_blkInit, blkIo := at_blkIo, putn := at_putn, stop := at_stop,
    killed := at_killed, panic := at_panic, inbuf := at_inbuf, outbuf := at_outbuf,
    blockbuf := at_blockbuf, P := at_P, work := 0x81000000, workTop := 0x82000000,
    queue := at_queue, queueEnd := at_queueEnd,
    code := textBytes.mapIdx fun i b => (0x80000000 + i, b), ranges := 2 }

/-- the rights that kernel.S has built in: read blocks 0..7, write blocks 4 and 5 -/
def kernelSetup : Setup := ⟨[⟨0, 8⟩], [⟨4, 2⟩], 0, 0x80400000, 65536⟩

def inputBytes : List (BitVec 8) := (encode kernelSetup regs0).map UInt8.toBitVec

/-- the data in the linked file is the input that `Boot` asks for -/
theorem data_is_input : (bytes4 kernelData).take inputBytes.length = inputBytes := by
  decide +kernel

theorem text_small : textBytes.length ≤ 0x100000 := by decide +kernel
theorem input_small : inputBytes.length ≤ 0x1000 := by decide +kernel

/-- 32 MiB: everything from 0x80000000 to the end of nano's work area, as zeros -/
def ramSize : Nat := 0x2000000

/-- writing never takes a byte away -/
theorem load_some (vs : List (BitVec 8)) (m : Bytes) (a k : Nat) (h : (m[k]?).isSome = true) :
    ((load m a vs)[k]?).isSome = true := by
  induction vs generalizing m a with
  | nil => exact h
  | cons v vs ih =>
    rw [load]
    apply ih
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact h

def bootMem (program : List UInt8) : Bytes :=
  load (load (load (load ∅ 0x80000000 (List.replicate ramSize 0#8)) 0x80400000
    (program.map UInt8.toBitVec)) 0x80100000 inputBytes) 0x80000000 textBytes

theorem boot_ram (program : List UInt8) (a : Nat) (lo : 0x80000000 ≤ a) (hi : a < 0x82000000) :
    ((bootMem program)[a]?).isSome = true := by
  unfold bootMem
  apply load_some; apply load_some; apply load_some
  obtain ⟨i, e⟩ : ∃ i, a = 0x80000000 + i := ⟨a - 0x80000000, by omega⟩
  have lt : i < (List.replicate ramSize 0#8).length := by
    rw [List.length_replicate]; unfold ramSize; omega
  rw [e, load_get _ _ _ _ lt]
  rfl

def bootA (program : List UInt8) : A :=
  { startA with mem := bootMem program, rest := fun r => (startRegs.insert .mhartid 0#64).get? r }

def bootState (program : List UInt8) : St :=
  { (default : St) with regs := startRegs.insert .mhartid 0#64, mem := bootMem program }

theorem boot_rep (program : List UInt8) : Rep (bootState program) (bootA program) := by
  have h := start_rep.1
  have g : ∀ q : Register, Register.mhartid ≠ q →
      (bootState program).regs.get? q = startState.regs.get? q :=
    fun q ne => get_put startRegs .mhartid q 0#64 ne
  have ok : ∀ {q : Register} {v : Option (RegisterType q)}, Register.mhartid ≠ q →
      startState.regs.get? q = v → (bootState program).regs.get? q = v :=
    fun ne e => (g _ ne).trans e
  refine ⟨⟨⟨ok (by decide) h.mach.priv, ok (by decide) h.mach.hart, h.mach.misa.of (g _ (by decide)),
    ok (by decide) h.mach.mstatus, h.mach.mie0, h.mach.mprv, h.mach.sxl,
    ok (by decide) h.mach.mcountinhibit, ok (by decide) h.mach.minstretcfg,
    still (g _ (by decide)) h.mach.minstret, still (g _ (by decide)) h.mach.mideleg,
    still (g _ (by decide)) h.mach.mip, still (g _ (by decide)) h.mach.mie,
    still (g _ (by decide)) h.mach.sig_meip, still (g _ (by decide)) h.mach.sig_seip,
    ok (by decide) h.mach.elp, ok (by decide) h.mach.mseccfg, ok (by decide) h.mach.htif,
    ok (by decide) h.mach.pma, Proven.xpresent_insert h.mach.xs⟩, ?_, rfl,
    ok (by decide) h.mscratch, ok (by decide) h.mtvec, ok (by decide) h.medeleg,
    ok (by decide) h.mideleg, ok (by decide) h.satp, ok (by decide) h.senvcfg,
    ok (by decide) h.mepc, ok (by decide) h.mcause, ok (by decide) h.mtval,
    ok (by decide) h.mtime, ok (by decide) h.mtimecmp, ok (by decide) h.cfg, ok (by decide) h.pa,
    ok (by decide) h.menvcfg, ok (by decide) h.tlb, ok (by decide) h.mip, ok (by decide) h.mie,
    ok (by decide) h.mcounteren, ok (by decide) h.minstret, still (g _ (by decide)) h.nextPC, fun _ _ => rfl⟩,
    ok (by decide) start_rep.2⟩
  intro i
  exact (Proven.xval_insert_other (m := startRegs) (v := (0#64 : BitVec 64)) (r := .mhartid)
    (by decide) i).trans (h.x i)

theorem boot_witness (program : List UInt8) (len : program.length = winSize) :
    Fits image kernelSetup ∧ Boot image kernelSetup program ⟨bootState program, fun _ =>
      Vector.replicate 512 0, [], 0⟩ := by
  have t := text_small
  have i := input_small
  have h := (boot_rep program).1.mach
  refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
  refine
    { misa := ⟨0x800000000014112F#64, by
        show (startRegs.insert .mhartid 0#64).get? .misa = some 0x800000000014112F#64
        simp [startRegs, Std.ExtDHashMap.get?_insert], rfl⟩
      menv := ⟨0#64, (boot_rep program).1.menvcfg, by decide⟩
      machine := ⟨bootA program, by
        have same : (bootState program).regs.insert .menvcfg (0#64 : BitVec 64) =
            (bootState program).regs := by
          refine Std.ExtDHashMap.ext_get? (fun q => ?_)
          by_cases h : Register.menvcfg = q
          · subst h
            rw [Std.ExtDHashMap.get?_insert_self]
            exact (boot_rep program).1.menvcfg.symm
          exact get_put _ _ _ _ h
        have e : noMenv (bootState program) = bootState program := by
          unfold noMenv
          rw [same]
        show Rep (noMenv (bootState program)) (bootA program)
        rw [e]; exact boot_rep program, start_witness.off, start_witness.mpp, by show startM &&& keptMask = _; decide⟩
      hart0 := by
        show (startRegs.insert .mhartid 0#64).get? .mhartid = some 0#64
        simp [Std.ExtDHashMap.get?_insert]
      at_start := by
        exact (boot_rep program).2
      code := ?_
      input := ?_
      window := ⟨len, ?_⟩
      devices := ⟨Or.inr (by decide), Or.inr (by decide), fun b e => by
        have : (bootState program).regs.get? .htif_tohost_base = some none := h.htif
        rw [this] at e; cases e⟩
      fresh := ⟨rfl, rfl⟩
      ram := fun a lo hi => boot_ram program a lo hi }
  · intro c hc
    obtain ⟨k, hk, e⟩ := List.mem_mapIdx.1 hc
    subst e
    show (bootMem program)[0x80000000 + k]? = _
    exact load_get _ _ _ _ hk
  · intro k hk
    have e : ({ kernelSetup with blocks := 0 } : Setup) = kernelSetup := rfl
    have hk' : k < inputBytes.length := by simpa [inputBytes, e] using hk
    show (bootMem program)[0x80100000 + k]? = _
    unfold bootMem
    rw [load_above _ _ _ _ (by omega), load_get _ _ _ _ hk']
    simp [inputBytes, e]
  · intro k hk
    have hk' : k < (program.map UInt8.toBitVec).length := by simpa using hk
    show (bootMem program)[0x80400000 + k]? = _
    unfold bootMem
    rw [load_above _ _ _ _ (by omega), load_above _ _ _ _ (by omega), load_get _ _ _ _ hk']
    simp

theorem boot_meetable : ∃ u program x, Fits image u ∧ Boot image u program x :=
  ⟨kernelSetup, List.replicate winSize 0, _, boot_witness _ List.length_replicate⟩

end Restricted.Kernel
