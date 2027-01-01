/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- A wrong version of `NanoDoes`, refused. Up to commit 47489fd the premises did not say that the
register `pmpaddr_n` exists. The model reads it on every fetch, so that version is false for the
image, and what assumed it said nothing. -/
import Restricted.KernelBoot

set_option maxRecDepth 1000000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc reg)

theorem pmp_absent (s : St) (a : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload)
    {c : _} (hc : s.regs.get? .pmpcfg_n = some c) (hn : s.regs.get? .pmpaddr_n = none) :
    pmpCheck (.Physaddr a) w acc .Machine s = .error .Unreachable s := by
  sail_eval [hc, hn]

def badRegs (m : Proven.Regs) : Proven.Regs :=
  let m := m.erase .pmpaddr_n
  let m := m.insert .mstatus 0x0000000A00000000#64
  let m := m.insert .PC at_decide
  let m := m.insert .x1 0#64
  let m := m.insert .x2 0x82000000#64
  let m := m.insert .x10 at_inbuf
  let m := m.insert .x11 472#64
  let m := m.insert .x12 0x81000000#64
  m.insert .x13 at_outbuf

/-- the start state of `Boot`, as if box.S had called `decide`, but without `pmpaddr_n` -/
def bad (program : List UInt8) : St :=
  { bootState program with regs := badRegs (bootState program).regs }

theorem get_bad (program : List UInt8) (r : Register)
    (h : r ∉ [Register.pmpaddr_n, .mstatus, .PC, .x1, .x2, .x10, .x11, .x12, .x13]) :
    (bad program).regs.get? r = (bootState program).regs.get? r := by
  simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [bad, badRegs, Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_erase, Ne.symm h0, Ne.symm h1,
    Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8]

theorem fetch_absent {s : St} {m} (h : Mach s m) (hpc : s.regs.get? .PC = some at_decide)
    {c : _} (hc : s.regs.get? .pmpcfg_n = some c) (hn : s.regs.get? .pmpaddr_n = none) :
    fetch () s = .error .Unreachable s := by
  have al : at_decide.toNat % 4 = 0 := by decide
  have := Proven.access0 al; have := Proven.access1 al
  have := Proven.aligned_v al; have := Proven.aligned_p al
  have := in_low (a := at_decide) (n := 4) (by decide) (by decide)
  have addr : BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (.Virtaddr at_decide))))) 0 = at_decide := by
    simp [Proven.bits_of_physaddr_mk, Proven.bits_of_virtaddr_mk]
  simp only [at_decide] at *
  have := pmp_absent s 0x80000210#64 4 (.InstructionFetch ()) hc hn
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.pma; have := h.htif
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset]
    [*, addr, ram, hartSupports, matching_pma_region, matching_pma_region_bits_range, override_PMA,
      Functions.not]

/-- without `pmpaddr_n` the model takes no step at all -/
theorem no_step (s : St) (m : BitVec 64) (h : Mach s m) (hpc : s.regs.get? .PC = some at_decide)
    (c : _) (hc : s.regs.get? .pmpcfg_n = some c) (hn : s.regs.get? .pmpaddr_n = none)
    (t : St) : ¬ StepTo s t := by
  rintro ⟨n, w, b, e⟩
  revert e
  have g : ∀ q : Register, Register.minstret_increment ≠ q →
      (s.regs.insert .minstret_increment true).get? q = s.regs.get? q :=
    fun q ne => get_put s.regs .minstret_increment q true ne
  have h1 : Mach { s with regs := s.regs.insert .minstret_increment true } m :=
    ⟨(g _ (by decide)).trans h.priv, (g _ (by decide)).trans h.hart, h.misa.of (g _ (by decide)),
      (g _ (by decide)).trans h.mstatus, h.mie0, h.mprv, h.sxl,
      (g _ (by decide)).trans h.mcountinhibit, (g _ (by decide)).trans h.minstretcfg,
      still (g _ (by decide)) h.minstret, still (g _ (by decide)) h.mideleg,
      still (g _ (by decide)) h.mip, still (g _ (by decide)) h.mie,
      still (g _ (by decide)) h.sig_meip, still (g _ (by decide)) h.sig_seip,
      (g _ (by decide)).trans h.elp, (g _ (by decide)).trans h.mseccfg,
      (g _ (by decide)).trans h.htif, (g _ (by decide)).trans h.pma, Proven.xpresent_insert h.xs⟩
  have hf := fetch_absent h1 ((g _ (by decide)).trans hpc) ((g _ (by decide)).trans hc)
    ((g _ (by decide)).trans hn)
  have hd := no_interrupt h1
  have := h1.priv; have := h1.hart
  have := h.priv; have := h.hart; have := h.mcountinhibit; have := h.minstretcfg
  have stop : try_step n w s = .error .Unreachable
      { s with regs := s.regs.insert .minstret_increment true } := by
    sail_eval frozen[LeanRV64D.Functions.fetch, LeanRV64D.Functions.dispatchInterrupt] [*]
  intro e
  rw [stop] at e
  cases e

theorem mach_bad (program : List UInt8) : Mach (bad program) 0x0000000A00000000#64 := by
  have h := (boot_rep program).1.mach
  have keep : ∀ r, r ∉ [Register.pmpaddr_n, .mstatus, .PC, .x1, .x2, .x10, .x11, .x12, .x13] →
      (bad program).regs.get? r = (bootState program).regs.get? r := get_bad program
  have ms : (bad program).regs.get? .mstatus = some 0x0000000A00000000#64 := by
    simp [bad, badRegs, Std.ExtDHashMap.get?_insert]
  refine ⟨(keep _ (by decide)).trans h.priv, (keep _ (by decide)).trans h.hart,
    h.misa.of (keep _ (by decide)), ms, by decide, by decide, by decide,
    (keep _ (by decide)).trans h.mcountinhibit, (keep _ (by decide)).trans h.minstretcfg,
    still (keep _ (by decide)) h.minstret, still (keep _ (by decide)) h.mideleg,
    still (keep _ (by decide)) h.mip, still (keep _ (by decide)) h.mie,
    still (keep _ (by decide)) h.sig_meip, still (keep _ (by decide)) h.sig_seip,
    (keep _ (by decide)).trans h.elp, (keep _ (by decide)).trans h.mseccfg,
    (keep _ (by decide)).trans h.htif, (keep _ (by decide)).trans h.pma, ?_⟩
  intro r hr
  have ne : r ≠ Register.pmpaddr_n := fun e => by rw [e] at hr; exact absurd hr (by decide)
  have := h.xs r hr
  simp [bad, badRegs, Std.ExtDHashMap.contains_insert, Std.ExtDHashMap.contains_erase, Ne.symm ne, this]

/-- the assumption as it was until 47489fd -/
def NanoDoesNoPmpaddr (I : Image) : Prop :=
  ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 128 → Mach s 0x0000000A00000000#64 →
    Present s I.work.toNat I.workTop.toNat → Present s I.outbuf.toNat (I.outbuf.toNat + 64) →
    (reg s 1).toNat < I.inbuf.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∀ c ∈ I.code, s.mem[c.1]? = some c.2) →
    pc s = some I.decide → reg s 10 = I.inbuf → (reg s 11).toNat = (encode u p).length →
    reg s 12 = I.work → reg s 13 = I.outbuf → reg s 2 = I.workTop → (reg s 1).toNat % 4 = 0 →
    Holds s I.inbuf.toNat (encode u p) →
    ∃ k s', Steps k s s' ∧
      (∀ j t, j ≤ k → Steps j s t → (j = k → t = s') ∧
        (j < k → (∃ c, pc t = some c ∧ I.decide.toNat ≤ c.toNat ∧ c.toNat < I.decideEnd.toNat) ∧
          t.regs.get? .cur_privilege = some .Machine ∧
          /- there is a next state, and it does not depend on `try_step`'s two arguments -/
          ∃ t', ∀ n w, try_step n w t = .ok false t')) ∧
      Returns s s' ∧ reg s' 10 = 0 ∧ reg s' 11 = 24 ∧
      Holds s' I.outbuf.toNat (_root_.m (encode u p)) ∧
      SameOutside s s' [(I.outbuf.toNat, I.outbuf.toNat + 64), (I.work.toNat, I.workTop.toNat)]

theorem not_nanoDoes : ¬ NanoDoesNoPmpaddr image := by
  intro nano
  let program : List UInt8 := List.replicate winSize 0
  have len : program.length = winSize := List.length_replicate
  have boot := (boot_witness program len).2
  have img : image.inbuf = 0x80100000#64 ∧ image.work = 0x81000000#64 ∧
      image.workTop = 0x82000000#64 ∧ image.outbuf = 0x801001e0#64 ∧
      image.decide = at_decide := by decide +kernel
  have m := mach_bad program
  have r1 : Kernel.reg (bad program) 1 = 0#64 := by
    simp [Kernel.reg, Proven.xval, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r2 : Kernel.reg (bad program) 2 = 0x82000000#64 := by
    simp [Kernel.reg, Proven.xval, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r10 : Kernel.reg (bad program) 10 = at_inbuf := by
    simp [Kernel.reg, Proven.xval, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r11 : Kernel.reg (bad program) 11 = 472#64 := by
    simp [Kernel.reg, Proven.xval, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r12 : Kernel.reg (bad program) 12 = 0x81000000#64 := by
    simp [Kernel.reg, Proven.xval, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have r13 : Kernel.reg (bad program) 13 = at_outbuf := by
    simp [Kernel.reg, Proven.xval, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have pcs : pc (bad program) = some at_decide := by
    simp [pc, bad, badRegs, Std.ExtDHashMap.get?_insert]
  have present : ∀ lo hi : Nat, 0x80000000 ≤ lo → hi ≤ 0x82000000 → Present (bad program) lo hi :=
    fun lo hi a b j j1 j2 => boot.ram j (by omega) (by omega)
  have cfg : ∃ c, (bad program).regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8 :=
    ⟨_, (get_bad program _ (by decide)).trans (boot_rep program).1.cfg, start_witness.off⟩
  have size : (encode { kernelSetup with blocks := 0 } regs0).length = 472 := by decide +kernel
  obtain ⟨k, s', path, -, -, a0, -⟩ := nano (bad program) { kernelSetup with blocks := 0 } regs0
    (by decide) (by decide) m
    (by rw [img.2.1, img.2.2.1]; exact present _ _ (by decide) (by decide))
    (by rw [img.2.2.2.1]; exact present _ _ (by decide) (by decide))
    (by rw [r1, img.1]; decide) cfg boot.code (by rw [img.2.2.2.2]; exact pcs)
    (by rw [r10, img.1]; rfl) (by rw [r11, size]; rfl) (by rw [r12, img.2.1])
    (by rw [r13, img.2.2.2.1]; rfl) (by rw [r2, img.2.2.1]) (by rw [r1]; decide)
    (by rw [img.1]; exact boot.input)
  cases path with
  | nil =>
    rw [r10] at a0
    exact absurd a0 (by decide)
  | cons step _ =>
    obtain ⟨c, hc, -⟩ := cfg
    exact no_step (bad program) _ m pcs c hc
      (by simp [bad, badRegs, Std.ExtDHashMap.get?_insert, Std.ExtDHashMap.get?_erase]) _ step

end Link

#print axioms Link.not_nanoDoes
