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
    code := textBytes.mapIdx fun i b => (0x80000000 + i, b) }

/-- the rights that kernel.S has built in: read blocks 0..7, write blocks 4 and 5 -/
def kernelSetup : Setup := ⟨[⟨0, 8⟩], [⟨4, 2⟩], 0, 0x80400000, 65536⟩

def inputBytes : List (BitVec 8) := (encode kernelSetup regs0).map UInt8.toBitVec

/-- the data in the linked file is the input that `Boot` asks for -/
theorem data_is_input : (bytes4 kernelData).take inputBytes.length = inputBytes := by
  decide +kernel

theorem text_small : textBytes.length ≤ 0x100000 := by decide +kernel
theorem input_small : inputBytes.length ≤ 0x1000 := by decide +kernel

def bootMem (program : List UInt8) : Bytes :=
  load (load (load ∅ 0x80400000 (program.map UInt8.toBitVec)) 0x80100000 inputBytes)
    0x80000000 textBytes

def bootState (program : List UInt8) : St :=
  { (default : St) with regs := startRegs, mem := bootMem program }

theorem boot_witness (program : List UInt8) (len : program.length = winSize) :
    Fits kernelSetup ∧ Boot image kernelSetup program ⟨bootState program, fun _ =>
      Vector.replicate 512 0, [], 0⟩ := by
  have t := text_small
  have i := input_small
  have h := start_rep.1.mach
  refine ⟨⟨⟨rfl, rfl⟩, by decide⟩, ?_⟩
  refine
    { machine := ⟨startM, ⟨h.priv, h.hart, h.misa, h.mstatus, h.mie0, h.mprv, h.sxl,
        h.mcountinhibit, h.minstretcfg, h.minstret, h.mideleg, h.mip, h.mie, h.sig_meip,
        h.sig_seip, h.elp, h.mseccfg, h.htif, h.pma, h.xs⟩⟩
      pmp_off := ⟨Vector.replicate 64 0#8, by
        show startRegs.get? .pmpcfg_n = _
        unfold startRegs
        simp [Std.ExtDHashMap.get?_insert], fun j hj => by
          rw [getElem!_pos _ j hj]; simp⟩
      at_start := by
        show startRegs.get? .PC = some at_start
        unfold startRegs
        simp [Std.ExtDHashMap.get?_insert, at_start]
      code := ?_
      input := ?_
      window := ⟨len, ?_⟩
      devices := ⟨Or.inr (by decide), Or.inr (by decide), fun b e => by
        have : (bootState program).regs.get? .htif_tohost_base = some none := h.htif
        rw [this] at e; cases e⟩
      fresh := ⟨rfl, rfl⟩ }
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

theorem boot_meetable : ∃ u program x, Fits u ∧ Boot image u program x :=
  ⟨kernelSetup, List.replicate winSize 0, _, boot_witness _ List.length_replicate⟩

end Restricted.Kernel
