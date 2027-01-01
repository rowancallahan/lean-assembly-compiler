/- General step lemmas for our own code in Machine mode. The registers and memory are arbitrary;
`Mach` fixes only what the step itself looks at. -/
import Restricted.Instr
import Nano.Base.Riscv.Steps.GenRegs
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

/-- PMP lets Machine mode through, in every state with the same PMP registers. -/
def PmpFree (s : St) (a : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload) : Prop :=
  ∀ t : St, t.regs.get? .pmpcfg_n = s.regs.get? .pmpcfg_n →
    t.regs.get? .pmpaddr_n = s.regs.get? .pmpaddr_n →
    pmpCheck (.Physaddr a) w acc .Machine t = .ok none t

/-- what is asked of `misa`: 64-bit, with C, M, S and U. QEMU 8.2's start has these. -/
def MisaOk (v : BitVec 64) : Prop :=
  _get_Misa_C v = 1#1 ∧ _get_Misa_M v = 1#1 ∧ _get_Misa_S v = 1#1 ∧ _get_Misa_U v = 1#1 ∧
    _get_Misa_MXL v = 2#2

def HasMisa (s : St) : Prop := ∃ v, s.regs.get? .misa = some v ∧ MisaOk v

theorem HasMisa.of {s t : St} (h : HasMisa s) (e : t.regs.get? .misa = s.regs.get? .misa) :
    HasMisa t := by
  obtain ⟨v, a, ok⟩ := h
  exact ⟨v, e.trans a, ok⟩

/-- Machine mode, running, interrupts off (`MIE = 0`), no MPRV, no `tohost`. -/
structure Mach (s : St) (m : BitVec 64) : Prop where
  priv : s.regs.get? .cur_privilege = some .Machine
  hart : s.regs.get? .hart_state = some (.HART_ACTIVE ())
  misa : HasMisa s
  mstatus : s.regs.get? .mstatus = some m
  mie0 : _get_Mstatus_MIE m = 0#1
  mprv : _get_Mstatus_MPRV m = 0#1
  sxl : _get_Mstatus_SXL m = 2#2
  mcountinhibit : s.regs.get? .mcountinhibit = some 0#32
  minstretcfg : s.regs.get? .minstretcfg = some 0#64
  minstret : ∃ v, s.regs.get? .minstret = some v
  mideleg : ∃ v, s.regs.get? .mideleg = some v
  mip : ∃ v, s.regs.get? .mip = some v
  mie : ∃ v, s.regs.get? .mie = some v
  sig_meip : ∃ v, s.regs.get? .sig_meip = some v
  sig_seip : ∃ v, s.regs.get? .sig_seip = some v
  elp : s.regs.get? .elp = some 0#1
  mseccfg : s.regs.get? .mseccfg = some 0#64
  htif : s.regs.get? .htif_tohost_base = some none
  pma : s.regs.get? .pma_regions = some [ram]
  xs : Proven.xpresent s.regs

/-- A word of code: aligned, below 4 GiB, in memory, and PMP lets Machine mode fetch it. -/
structure Code (s : St) (pc : BitVec 64) (w : BitVec 32) : Prop where
  align : pc.toNat % 4 = 0
  /-- in RAM: above every device -/
  low : 0x80000000 ≤ pc.toNat
  top : pc.toNat + 4 ≤ 0x100000000
  b0 : s.mem[pc.toNat]? = some (w.extractLsb' 0 8)
  b1 : s.mem[pc.toNat + 1]? = some (w.extractLsb' 8 8)
  b2 : s.mem[pc.toNat + 2]? = some (w.extractLsb' 16 8)
  b3 : s.mem[pc.toNat + 3]? = some (w.extractLsb' 24 8)
  pmp : PmpFree s pc 4 (.InstructionFetch ())
  long : isRVC (w.setWidth 16) = false

theorem in_low {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 12) (hi : a.toNat + n ≤ 0x100000000) :
    range_subset a (BitVec.ofNat 64 n) 0#64 0x100000000#64 = true := by
  simp [range_subset, zopz0zIzJ_u, Proven.toNatInt_eq, BitVec.toNat_sub, BitVec.toNat_add]; omega

theorem word_bytes (w : BitVec 32) :
    ((w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 : BitVec 32)) = w := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 24 = 16 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 16 = 8 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 8 = 0 + 8 from rfl)]
  exact BitVec.extractLsb'_eq_self

theorem fetch_way {s : St} {m pc w} (h : Mach s m) (c : Code s pc w)
    (hpc : s.regs.get? .PC = some pc) : fetch () s = .ok (.F_Base w) s := by
  have := Proven.access0 c.align; have := Proven.access1 c.align
  have := Proven.aligned_v c.align; have := Proven.aligned_p c.align
  have := in_low (n := 4) (by decide) c.top
  have := c.b0; have := c.b1; have := c.b2; have := c.b3; have := c.long; have := c.low
  have addr : BitVec.addInt (bits_of_physaddr (.Physaddr (zero_extend
      (bits_of_virtaddr (.Virtaddr pc))))) 0 = pc := by
    simp [Proven.bits_of_physaddr_mk, Proven.bits_of_virtaddr_mk]
  have := c.pmp s rfl rfl
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.pma; have := h.htif
  have := word_bytes w
  sail_eval frozen[LeanRV64D.Functions.pmpCheck, LeanRV64D.Functions.range_subset]
    [*, addr, ram, hartSupports, matching_pma_region, matching_pma_region_bits_range, override_PMA,
      Functions.not]
  all_goals rfl

theorem no_interrupt {s : St} {m} (h : Mach s m) :
    dispatchInterrupt .Machine s = .ok none s := by
  obtain ⟨a, ha⟩ := h.mideleg; obtain ⟨b, hb⟩ := h.mip; obtain ⟨c, hc⟩ := h.mie
  obtain ⟨d, hd⟩ := h.sig_meip; obtain ⟨e, he⟩ := h.sig_seip
  have := h.priv; obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := h.misa; have := h.mstatus; have := h.mie0
  sail_eval [*]
  all_goals rfl

/-- The state `execute` runs in. -/
def next (s : St) (pc : BitVec 64) : St :=
  { s with regs := (s.regs.insert .minstret_increment true).insert .nextPC (BitVec.addInt pc 4) }

/-- One step of our code: fetch, decode, execute, retire. Only `execute` differs by instruction. -/
theorem step_way {s t : St} {m pc w i} {n r : BitVec 64} (h : Mach s m) (c : Code s pc w)
    (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (hn : t.regs.get? .nextPC = some n) (hm : t.regs.get? .minstret = some r)
    (hi : t.regs.get? .minstret_increment = some true) :
    try_step 0 false s = .ok false { t with regs := (t.regs.insert .PC n).insert .minstret (r + 1) } := by
  have h1 : Mach { s with regs := s.regs.insert .minstret_increment true } m := by
    constructor <;> (try simp [Std.ExtDHashMap.get?_insert]) <;>
      first
        | exact h.priv | exact h.hart | exact h.misa.of (by simp [Std.ExtDHashMap.get?_insert]) | exact h.mstatus | exact h.mie0 | exact h.mprv | exact h.sxl
        | exact h.mcountinhibit | exact h.minstretcfg | exact h.minstret | exact h.mideleg
        | exact h.mip | exact h.mie | exact h.sig_meip | exact h.sig_seip | exact h.elp
        | exact h.mseccfg | exact h.htif | exact h.pma
        | exact fun r hr => by simp [Std.ExtDHashMap.contains_insert, h.xs r hr]
  have pc1 : (s.regs.insert .minstret_increment true).get? .PC = some pc := by
    simp [Std.ExtDHashMap.get?_insert, hpc]
  have c1 : Code { s with regs := s.regs.insert .minstret_increment true } pc w :=
    ⟨c.align, c.low, c.top, c.b0, c.b1, c.b2, c.b3,
      fun u a b => c.pmp u (a.trans (by simp [Std.ExtDHashMap.get?_insert]))
        (b.trans (by simp [Std.ExtDHashMap.get?_insert])), c.long⟩
  have hf := fetch_way h1 c1 pc1
  have hd := no_interrupt h1
  have hdec := decode _ h1
  have := h1.priv; have := h1.hart; have := h1.elp
  have := h.priv; have := h.hart; have := h.mcountinhibit; have := h.minstretcfg
  unfold next at exec
  sail_eval frozen[LeanRV64D.Functions.fetch, LeanRV64D.Functions.dispatchInterrupt,
      LeanRV64D.Functions.ext_decode, LeanRV64D.Functions.execute]
    [*]
  all_goals rfl

/-- the same for an instruction that switches the count of instructions off for itself -/
theorem step_quiet {s t : St} {m pc w i} {n : BitVec 64} (h : Mach s m) (c : Code s pc w)
    (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()))
    (hn : t.regs.get? .nextPC = some n)
    (hi : t.regs.get? .minstret_increment = some false) :
    try_step 0 false s = .ok false { t with regs := t.regs.insert .PC n } := by
  have h1 : Mach { s with regs := s.regs.insert .minstret_increment true } m := by
    constructor <;> (try simp [Std.ExtDHashMap.get?_insert]) <;>
      first
        | exact h.priv | exact h.hart | exact h.misa.of (by simp [Std.ExtDHashMap.get?_insert]) | exact h.mstatus | exact h.mie0 | exact h.mprv | exact h.sxl
        | exact h.mcountinhibit | exact h.minstretcfg | exact h.minstret | exact h.mideleg
        | exact h.mip | exact h.mie | exact h.sig_meip | exact h.sig_seip | exact h.elp
        | exact h.mseccfg | exact h.htif | exact h.pma
        | exact fun r hr => by simp [Std.ExtDHashMap.contains_insert, h.xs r hr]
  have pc1 : (s.regs.insert .minstret_increment true).get? .PC = some pc := by
    simp [Std.ExtDHashMap.get?_insert, hpc]
  have c1 : Code { s with regs := s.regs.insert .minstret_increment true } pc w :=
    ⟨c.align, c.low, c.top, c.b0, c.b1, c.b2, c.b3,
      fun u a b => c.pmp u (a.trans (by simp [Std.ExtDHashMap.get?_insert]))
        (b.trans (by simp [Std.ExtDHashMap.get?_insert])), c.long⟩
  have hf := fetch_way h1 c1 pc1
  have hd := no_interrupt h1
  have hdec := decode _ h1
  have := h1.priv; have := h1.hart; have := h1.elp
  have := h.priv; have := h.hart; have := h.mcountinhibit; have := h.minstretcfg
  unfold next at exec
  sail_eval frozen[LeanRV64D.Functions.fetch, LeanRV64D.Functions.dispatchInterrupt,
      LeanRV64D.Functions.ext_decode, LeanRV64D.Functions.execute]
    [*]
  all_goals rfl

end Restricted
