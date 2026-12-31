/- One instruction of each group, run from a concrete User state: the hypotheses of the
statements are met by steps that fetch and run code. -/
import Restricted.Theorem
import Nano.Base.Riscv.Steps.SailEval
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted

/-- The low 4 GiB, devices too: everything allowed by the memory attributes. -/
def ram : PMA_Region :=
  ⟨0#64, 0x100000000#64,
    { mem_type := default, cacheable := true, coherent := true, executable := true,
      readable := true, writable := true, read_idempotent := true, write_idempotent := true,
      misaligned_exceptions := default, atomic_support := default, reservability := default,
      supports_cbo_zero := true, supports_pte_read := true, supports_pte_write := true,
      misaligned_atomicity_granule_size_exp := 0,
      vector_misaligned_atomicity_granule_size_exp := 0 }, default⟩

/-- One entry, open to all of memory. -/
def openCfg : Vector (BitVec 8) 64 := (Vector.replicate 64 0#8).set 0 0x1F#8
def openAdr : Vector (BitVec 64) 64 := (Vector.replicate 64 0#64).set 0 0x3FFFFFFFFFFFFF#64
/-- Entry 0 opens the code page `[0x80000000, 0x80001000)`, entry 1 closes everything else. -/
def closedCfg : Vector (BitVec 8) 64 := ((Vector.replicate 64 0#8).set 0 0x1F#8).set 1 0x18#8
def closedAdr : Vector (BitVec 64) 64 :=
  ((Vector.replicate 64 0#64).set 0 0x200001FF#64).set 1 0x3FFFFFFFFFFFFF#64

/-- User mode, `mtvec = 0x1000`, `stvec = 0x2000`, PMP entry 0 (NAPOT, RWX) open to all of
memory, attributes over the low 4 GiB, the word `i` at `0x80000000`, `x2 = 0x80001000`. -/
structure Ready (s : St) (i : BitVec 32) (d : BitVec 64) (p : Privilege := .User)
    (cfg : Vector (BitVec 8) 64 := openCfg) (adr : Vector (BitVec 64) 64 := openAdr)
    (sp : BitVec 64 := 0x80001000#64) : Prop where
  cur_privilege : s.regs.get? .cur_privilege = some p
  hart_state : s.regs.get? .hart_state = some (.HART_ACTIVE ())
  misa : s.regs.get? .misa = some (0x800000000014112F#64)
  mstatus : s.regs.get? .mstatus = some (0x0000000A00000000#64)
  mcountinhibit : s.regs.get? .mcountinhibit = some (0#32)
  minstretcfg : s.regs.get? .minstretcfg = some (0#64)
  minstret : s.regs.get? .minstret = some (0#64)
  mideleg : s.regs.get? .mideleg = some (0#64)
  mip : s.regs.get? .mip = some (0#64)
  mie : s.regs.get? .mie = some (0#64)
  sig_meip : s.regs.get? .sig_meip = some (0#1)
  sig_seip : s.regs.get? .sig_seip = some (0#1)
  medeleg : s.regs.get? .medeleg = some (d)
  mtvec : s.regs.get? .mtvec = some (0x1000#64)
  stvec : s.regs.get? .stvec = some (0x2000#64)
  mcause : s.regs.get? .mcause = some (0#64)
  mtval : s.regs.get? .mtval = some (0#64)
  mepc : s.regs.get? .mepc = some (0#64)
  scause : s.regs.get? .scause = some (0#64)
  stval : s.regs.get? .stval = some (0#64)
  sepc : s.regs.get? .sepc = some (0#64)
  pmpcfg_n : s.regs.get? .pmpcfg_n = some cfg
  pmpaddr_n : s.regs.get? .pmpaddr_n = some adr
  satp : s.regs.get? .satp = some (0#64)
  elp : s.regs.get? .elp = some (0#1)
  mseccfg : s.regs.get? .mseccfg = some (0#64)
  menvcfg : s.regs.get? .menvcfg = some (0#64)
  senvcfg : s.regs.get? .senvcfg = some (0#64)
  htif_tohost_base : s.regs.get? .htif_tohost_base = some (none)
  pma_regions : s.regs.get? .pma_regions = some ([ram])
  x1 : s.regs.get? .x1 = some (0#64)
  x2 : s.regs.get? .x2 = some sp
  PC : s.regs.get? .PC = some (0x80000000#64)
  nextPC : s.regs.get? .nextPC = some (0#64)
  mcounteren : s.regs.get? .mcounteren = some 1#32
  scounteren : s.regs.get? .scounteren = some 1#32
  mcycle : s.regs.get? .mcycle = some 7#64
  data : ∀ k < 8, s.mem[0x80001000 + k]? = some 0#8
  m0 : s.mem[0x80000000]? = some (i.extractLsb' 0 8)
  m1 : s.mem[0x80000001]? = some (i.extractLsb' 8 8)
  m2 : s.mem[0x80000002]? = some (i.extractLsb' 16 8)
  m3 : s.mem[0x80000003]? = some (i.extractLsb' 24 8)

/-- Such a state exists, for every word and every delegation. -/
def machine (i : BitVec 32) (d : BitVec 64) (p : Privilege := .User)
    (cfg : Vector (BitVec 8) 64 := openCfg) (adr : Vector (BitVec 64) 64 := openAdr)
    (sp : BitVec 64 := 0x80001000#64) : St :=
  { (default : St) with
    regs := (∅ : Std.ExtDHashMap Register RegisterType)
      |>.insert .cur_privilege p
      |>.insert .hart_state (.HART_ACTIVE ())
      |>.insert .misa (0x800000000014112F#64)
      |>.insert .mstatus (0x0000000A00000000#64)
      |>.insert .mcountinhibit (0#32)
      |>.insert .minstretcfg (0#64)
      |>.insert .minstret (0#64)
      |>.insert .mideleg (0#64)
      |>.insert .mip (0#64)
      |>.insert .mie (0#64)
      |>.insert .sig_meip (0#1)
      |>.insert .sig_seip (0#1)
      |>.insert .medeleg (d)
      |>.insert .mtvec (0x1000#64)
      |>.insert .stvec (0x2000#64)
      |>.insert .mcause (0#64)
      |>.insert .mtval (0#64)
      |>.insert .mepc (0#64)
      |>.insert .scause (0#64)
      |>.insert .stval (0#64)
      |>.insert .sepc (0#64)
      |>.insert .pmpcfg_n cfg
      |>.insert .pmpaddr_n adr
      |>.insert .satp (0#64)
      |>.insert .elp (0#1)
      |>.insert .mseccfg (0#64)
      |>.insert .menvcfg (0#64)
      |>.insert .senvcfg (0#64)
      |>.insert .htif_tohost_base (none)
      |>.insert .pma_regions ([ram])
      |>.insert .x1 (0#64)
      |>.insert .x2 sp
      |>.insert .mtime 0#64 |>.insert .mtimecmp 5#64
      |>.insert .PC (0x80000000#64)
      |>.insert .nextPC (0#64)
      |>.insert .mcounteren 1#32 |>.insert .scounteren 1#32 |>.insert .mcycle 7#64
    mem := (∅ : Std.ExtHashMap Nat (BitVec 8))
      |>.insert 0x80001000 0#8 |>.insert 0x80001001 0#8 |>.insert 0x80001002 0#8
      |>.insert 0x80001003 0#8 |>.insert 0x80001004 0#8 |>.insert 0x80001005 0#8
      |>.insert 0x80001006 0#8 |>.insert 0x80001007 0#8
      |>.insert 0x80000000 (i.extractLsb' 0 8)
      |>.insert 0x80000001 (i.extractLsb' 8 8)
      |>.insert 0x80000002 (i.extractLsb' 16 8)
      |>.insert 0x80000003 (i.extractLsb' 24 8) }

theorem machine_ready (i : BitVec 32) (d : BitVec 64) (p : Privilege)
    (cfg : Vector (BitVec 8) 64) (adr : Vector (BitVec 64) 64) (sp : BitVec 64 := 0x80001000#64) :
    Ready (machine i d p cfg adr sp) i d p cfg adr sp := by
  constructor
  case m0 => simp only [machine, Std.ExtHashMap.getElem?_insert]; rfl
  case m1 => simp only [machine, Std.ExtHashMap.getElem?_insert]; rfl
  case m2 => simp only [machine, Std.ExtHashMap.getElem?_insert]; rfl
  case m3 => simp only [machine, Std.ExtHashMap.getElem?_insert]; rfl
  case data =>
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [machine, Std.ExtHashMap.getElem?_insert]; rfl)
  all_goals simp [machine, Std.ExtDHashMap.get?_insert]

theorem Ready.user {s i d} (h : Ready s i d) : User s := h.cur_privilege

/-- Put every fact of `Ready` in the context. -/
macro "ready_facts " h:ident : tactic => `(tactic| (
  have := ($h).cur_privilege;
  have := ($h).hart_state;
  have := ($h).misa;
  have := ($h).mstatus;
  have := ($h).mcountinhibit;
  have := ($h).minstretcfg;
  have := ($h).minstret;
  have := ($h).mideleg;
  have := ($h).mip;
  have := ($h).mie;
  have := ($h).sig_meip;
  have := ($h).sig_seip;
  have := ($h).medeleg;
  have := ($h).mtvec;
  have := ($h).stvec;
  have := ($h).mcause;
  have := ($h).mtval;
  have := ($h).mepc;
  have := ($h).scause;
  have := ($h).stval;
  have := ($h).sepc;
  have := ($h).pmpcfg_n;
  have := ($h).pmpaddr_n;
  have := ($h).satp;
  have := ($h).elp;
  have := ($h).mseccfg;
  have := ($h).menvcfg;
  have := ($h).senvcfg;
  have := ($h).htif_tohost_base;
  have := ($h).pma_regions;
  have := ($h).x1;
  have := ($h).x2;
  have := ($h).PC;
  have := ($h).nextPC;
  have := ($h).mcounteren; have := ($h).scounteren; have := ($h).mcycle
  have := ($h).data 0 (by decide); have := ($h).data 1 (by decide)
  have := ($h).data 2 (by decide); have := ($h).data 3 (by decide)
  have := ($h).data 4 (by decide); have := ($h).data 5 (by decide)
  have := ($h).data 6 (by decide); have := ($h).data 7 (by decide)
  have := ($h).m0;
  have := ($h).m1;
  have := ($h).m2;
  have := ($h).m3;))

/-- Run one step of a `Ready` state. -/
macro "runs" h:ident : tactic => `(tactic| (
  ready_facts $h
  sail_eval [*, ram, openCfg, openAdr, closedCfg, closedAdr, hartSupports, matching_pma_region, matching_pma_region_bits_range,
    override_PMA, Functions.not]
  all_goals rfl))

/-- whole numbers: addi x3, x0, 1 -/
theorem run_add (s : St) (h : Ready s 0x00100193#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .User ∧ t.regs.get? .PC = some 0x80000004#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- jumps: jal x0, +8 -/
theorem run_jump (s : St) (h : Ready s 0x0080006f#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .User ∧ t.regs.get? .PC = some 0x80000008#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- loads: ld x3, 0(x2) -/
theorem run_load (s : St) (h : Ready s 0x00013183#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .User ∧ t.regs.get? .PC = some 0x80000004#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- stores: sd x1, 0(x2) -/
theorem run_store (s : St) (h : Ready s 0x00113023#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .User ∧ t.regs.get? .PC = some 0x80000004#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- CSR, allowed: csrr x3, cycle -/
theorem run_csr (s : St) (h : Ready s 0xC00021F3#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .User ∧ t.regs.get? .PC = some 0x80000004#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- CSR, refused: csrr x3, mstatus traps -/
theorem run_csr_mstatus (s : St) (h : Ready s 0x300021F3#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .Machine ∧ t.regs.get? .PC = some 0x1000#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- system: ecall -/
theorem run_ecall (s : St) (h : Ready s 0x00000073#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .Machine ∧ t.regs.get? .PC = some 0x1000#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- system: ecall, delegated by medeleg -/
theorem run_ecall_delegated (s : St) (h : Ready s 0x00000073#32 0x100#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .Supervisor ∧ t.regs.get? .PC = some 0x2000#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, h.cur_privilege]

/-- The `ecall` trap saves the program counter in `mepc` (used by a planted mistake). -/
theorem run_ecall_mepc (s : St) (h : Ready s 0x00000073#32 0#64) : ∃ t,
    try_step 0 false s = .ok false t ∧ t.regs.get? .mepc = some 0x80000000#64 := by
  refine ⟨?_, ?w, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert]

/-- In MACHINE mode `csrrw x0, mtvec, x2` writes mtvec (used by a planted mistake). -/
theorem run_csrw_mtvec (s : St) (h : Ready s 0x30511073#32 0#64 .Machine) : ∃ t,
    try_step 0 false s = .ok false t ∧ t.regs.get? .mtvec = some 0x80001000#64 := by
  refine ⟨?_, ?w, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert]

/-- a write to mstatus is refused: csrrw x0, mstatus, x1. The cause is 2, illegal instruction. -/
theorem run_csrw_mstatus (s : St) (h : Ready s 0x30009073#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .Machine ∧ t.regs.get? .PC = some 0x1000#64 ∧
    t.regs.get? .mcause = some 2#64 := by
  refine ⟨?_, ?w, ?_, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert]

/-- mret is refused in User mode. The cause is 2, illegal instruction. -/
theorem run_mret (s : St) (h : Ready s 0x30200073#32 0#64) : ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .Machine ∧ t.regs.get? .PC = some 0x1000#64 ∧
    t.regs.get? .mcause = some 2#64 := by
  refine ⟨?_, ?w, ?_, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert]

/-- `sd x1, 0(x2)` into the closed region traps: cause 7, store access fault. The byte aimed at is
as before. -/
theorem run_store_closed (s : St) (h : Ready s 0x00113023#32 0#64 .User closedCfg closedAdr) :
    ∃ t, try_step 0 false s = .ok false t ∧
    t.regs.get? .cur_privilege = some .Machine ∧ t.regs.get? .PC = some 0x1000#64 ∧
    t.regs.get? .mcause = some 7#64 ∧ t.mem[0x80001000]? = some 0#8 := by
  have d0 := h.data 0 (by decide)
  refine ⟨?_, ?w, ?_, ?_, ?_, ?_⟩
  case w => runs h
  all_goals simp_all [Std.ExtDHashMap.get?_insert]

end Restricted

/- The store runs used by statement 3. -/
namespace Restricted

/-- `sd x1, -8(x2)` under the closed configuration: inside the open page, so it is done. The byte
was not there before (`machine` holds none at `0x80000FF8`). -/
theorem run_store_open (s : St) (h : Ready s 0xFE113C23#32 0#64 .User closedCfg closedAdr) :
    ∃ t, try_step 0 false s = .ok false t ∧ t.regs.get? .cur_privilege = some .User ∧
    t.regs.get? .PC = some 0x80000004#64 ∧ t.mem[0x80000FF8]? = some 0#8 := by
  refine ⟨?_, ?w, ?_, ?_, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem_insert, h.cur_privilege]

/-- `sd x1, 8(x2)` with everything open: writes at `0x80001008`, above the code page. -/
theorem run_store_above (s : St) (h : Ready s 0x00113423#32 0#64) :
    ∃ t, try_step 0 false s = .ok false t ∧ t.mem[0x80001008]? = some 0#8 := by
  refine ⟨?_, ?w, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem_insert]

/-- `closedCfg` with one entry wrong: entry 1 grants everything instead of nothing. -/
def wrongCfg : Vector (BitVec 8) 64 := closedCfg.set 1 0x1F#8

/-- With it, `sd x1, 8(x2)` writes above the page. -/
theorem run_store_wrong_entry (s : St)
    (h : Ready s 0x00113423#32 0#64 .User wrongCfg closedAdr) :
    ∃ t, try_step 0 false s = .ok false t ∧ t.mem[0x80001008]? = some 0#8 := by
  refine ⟨?_, ?w, ?_⟩
  case w =>
    ready_facts h
    sail_eval [*, ram, wrongCfg, closedCfg, closedAdr, hartSupports, matching_pma_region,
      matching_pma_region_bits_range, override_PMA, Functions.not]
    all_goals rfl
  all_goals simp [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem_insert]

/-- With everything open and `x2` at `mtimecmp`, `sd x1, 0(x2)` sets the timer. -/
theorem run_store_timer (s : St)
    (h : Ready s 0x00113023#32 0#64 .User openCfg openAdr 0x2004000#64)
    (now : s.regs.get? .mtime = some 0#64) (old : s.regs.get? .mtimecmp = some 5#64) :
    ∃ t, try_step 0 false s = .ok false t ∧ t.regs.get? .mtimecmp = some 0#64 := by
  refine ⟨?_, ?w, ?_⟩
  case w => runs h
  all_goals simp [Std.ExtDHashMap.get?_insert]

end Restricted
