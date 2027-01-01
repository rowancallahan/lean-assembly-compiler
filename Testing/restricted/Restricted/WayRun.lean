/- The machine our code runs on, as a record, and one lemma for each instruction form: what one
`try_step` does to the record. -/
import Restricted.WayPmp
import Restricted.Many
import Restricted.Via
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Restricted
open Proven (xval xset storeBytes le8)

/-- the registers that some part of the system writes. The list is not a guess: `Body.rest` is
proved through every instruction of box.S. -/
def written : List Register :=
  Proven.xregs ++ [.PC, .nextPC, .minstret, .minstret_increment, .mcounteren, .mstatus, .mscratch,
    .mtvec, .medeleg, .mideleg, .satp, .senvcfg, .mepc, .mcause, .mtval, .mtime, .mtimecmp, .mip,
    .mie, .menvcfg, .pmpcfg_n, .pmpaddr_n, .tlb, .cur_privilege, .hart_state, .elp]

/-- a register that nothing in the system writes -/
def Kept (r : Register) : Prop := r ∉ written

theorem Kept.not_x {r : Register} (k : Kept r) : r ∉ Proven.xregs :=
  fun h => k (List.mem_append_left _ h)

theorem Kept.ne {r : Register} (k : Kept r) (q : Register) (h : q ∈ written) : r ≠ q :=
  fun e => k (e ▸ h)

/-- what the way up (`up` in box.S) writes, and `mcounteren`, which the proofs do not follow -/
def upWrites : List Register :=
  Proven.xregs ++ [.PC, .nextPC, .minstret, .minstret_increment, .mcounteren, .mscratch,
    .pmpcfg_n]

/-- what the kernel writes between the way up and the top of the loop -/
def roundWrites : List Register :=
  Proven.xregs ++ [.PC, .nextPC, .minstret, .minstret_increment, .mtvec, .mstatus]

/-- the count after `n` instructions -/
def ticks : Nat → BitVec 64 → BitVec 64
  | 0, x => x
  | n + 1, x => ticks n x + 1

@[ext] structure A where
  m : BitVec 64
  pc : BitVec 64
  x : Fin 32 → BitVec 64
  mem : Std.ExtHashMap Nat (BitVec 8)
  mscratch : BitVec 64
  mtvec : BitVec 64
  medeleg : BitVec 64
  mideleg : BitVec 64
  satp : BitVec 64
  senvcfg : BitVec 64
  mepc : BitVec 64
  mcause : BitVec 64
  mtval : BitVec 64
  mtime : BitVec 64
  mtimecmp : BitVec 64
  cfg : Vector (BitVec 8) 64
  pa : Vector (BitVec 64) 64
  tlb : RegisterType Register.tlb
  mip : BitVec 64
  mie : BitVec 64
  /-- the count of instructions; in a `Body` between fetch and retire it is the old one -/
  minstret : BitVec 64
  mcounteren : BitVec 32
  /-- the values of the registers that nothing in the system writes -/
  rest : (r : Register) → Option (RegisterType r)

/-- Everything but the program counter. -/
structure Body (u : St) (a : A) : Prop where
  mach : Mach u a.m
  x : ∀ i, xval u.regs i = a.x i
  mem : u.mem = a.mem
  mscratch : u.regs.get? .mscratch = some a.mscratch
  mtvec : u.regs.get? .mtvec = some a.mtvec
  medeleg : u.regs.get? .medeleg = some a.medeleg
  mideleg : u.regs.get? .mideleg = some a.mideleg
  satp : u.regs.get? .satp = some a.satp
  senvcfg : u.regs.get? .senvcfg = some a.senvcfg
  mepc : u.regs.get? .mepc = some a.mepc
  mcause : u.regs.get? .mcause = some a.mcause
  mtval : u.regs.get? .mtval = some a.mtval
  mtime : u.regs.get? .mtime = some a.mtime
  mtimecmp : u.regs.get? .mtimecmp = some a.mtimecmp
  cfg : u.regs.get? .pmpcfg_n = some a.cfg
  pa : u.regs.get? .pmpaddr_n = some a.pa
  menvcfg : u.regs.get? .menvcfg = some 0#64
  tlb : u.regs.get? .tlb = some a.tlb
  mip : u.regs.get? .mip = some a.mip
  mie : u.regs.get? .mie = some a.mie
  mcounteren : u.regs.get? .mcounteren = some a.mcounteren
  minstret : u.regs.get? .minstret = some a.minstret
  nextPC : ∃ v, u.regs.get? .nextPC = some v
  rest : ∀ r, Kept r → u.regs.get? r = a.rest r

def Rep (s : St) (a : A) : Prop := Body s a ∧ s.regs.get? .PC = some a.pc

/-- two states described by records that differ only in what `up` changes have the same
registers, but for those it writes -/
theorem Rep.same_but {w z : St} {a b : A} (r : Rep w a) (q : Rep z b)
    (e : b = { a with
      pc := b.pc, x := b.x, mem := b.mem, mscratch := b.mscratch, cfg := b.cfg, minstret := b.minstret })
    (reg : Register) (h : reg ∉ upWrites) : z.regs.get? reg = w.regs.get? reg := by
  by_cases k : Kept reg
  · rw [q.1.rest reg k, r.1.rest reg k, e]
  have m : reg ∈ written := Classical.not_not.1 k
  have nx : reg ∉ Proven.xregs := fun x => h (List.mem_append_left _ x)
  have nu : reg ∉ [Register.PC, .nextPC, .minstret, .minstret_increment, .mcounteren, .mscratch,
      .pmpcfg_n] := fun x => h (List.mem_append_right _ x)
  rcases List.mem_append.1 m with x | m
  · exact absurd x nx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m nu
  have hm : b.m = a.m := by rw [e]
  rcases m with c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c |
    c | c | c | c | c <;> subst c <;> first
    | (simp at nu; done)
    | (rw [q.1.mach.mstatus, r.1.mach.mstatus, hm])
    | (rw [q.1.mtvec, r.1.mtvec, e])
    | (rw [q.1.medeleg, r.1.medeleg, e])
    | (rw [q.1.mideleg, r.1.mideleg, e])
    | (rw [q.1.satp, r.1.satp, e])
    | (rw [q.1.senvcfg, r.1.senvcfg, e])
    | (rw [q.1.mepc, r.1.mepc, e])
    | (rw [q.1.mcause, r.1.mcause, e])
    | (rw [q.1.mtval, r.1.mtval, e])
    | (rw [q.1.mtime, r.1.mtime, e])
    | (rw [q.1.mtimecmp, r.1.mtimecmp, e])
    | (rw [q.1.mip, r.1.mip, e])
    | (rw [q.1.mie, r.1.mie, e])
    | (rw [q.1.menvcfg, r.1.menvcfg])
    | (rw [q.1.pa, r.1.pa, e])
    | (rw [q.1.tlb, r.1.tlb, e])
    | (rw [q.1.mach.priv, r.1.mach.priv])
    | (rw [q.1.mach.hart, r.1.mach.hart])
    | (rw [q.1.mach.elp, r.1.mach.elp])

def upd (x : Fin 32 → BitVec 64) (i : Fin 32) (v : BitVec 64) : Fin 32 → BitVec 64 :=
  fun j => if j = i ∧ j ≠ 0 then v else x j

theorem get_xset (m : Proven.Regs) (i : Fin 32) (v : BitVec 64) (r : Register)
    (hr : r ∉ Proven.xregs) : (xset m i v).get? r = m.get? r := by
  have ne : ∀ q ∈ Proven.xregs, q ≠ r := fun q hq e => hr (e ▸ hq)
  unfold Proven.xset
  split <;> first
    | rfl
    | (rw [Std.ExtDHashMap.get?_insert, dif_neg]; simpa using ne _ (by decide))

theorem get_put (m : Proven.Regs) (r q : Register) (v : RegisterType r) (h : r ≠ q) :
    (m.insert r v).get? q = m.get? q := by
  rw [Std.ExtDHashMap.get?_insert, dif_neg]; simpa using h

/-- Close a `Body` after one register write that is not one of its registers but `$h`'s. -/
macro "keep" h:ident : tactic => `(tactic| first
  | exact ($h).mscratch | exact ($h).mtvec | exact ($h).medeleg | exact ($h).mideleg
  | exact ($h).satp | exact ($h).senvcfg | exact ($h).mepc | exact ($h).mcause
  | exact ($h).mtval | exact ($h).mtime | exact ($h).mtimecmp | exact ($h).cfg | exact ($h).pa
  | exact ($h).menvcfg | exact ($h).tlb | exact ($h).mip | exact ($h).mie | exact ($h).mcounteren | exact ($h).minstret | exact ($h).nextPC
  | exact ($h).mach.priv | exact ($h).mach.hart | exact ($h).mach.misa | exact ($h).mach.mstatus
  | exact ($h).mach.mcountinhibit | exact ($h).mach.minstretcfg | exact ($h).mach.minstret
  | exact ($h).mach.mideleg | exact ($h).mach.mip | exact ($h).mach.mie
  | exact ($h).mach.sig_meip | exact ($h).mach.sig_seip | exact ($h).mach.elp
  | exact ($h).mach.mseccfg | exact ($h).mach.htif | exact ($h).mach.pma)

theorem still {m m' : Proven.Regs} {q : Register} (e : m'.get? q = m.get? q)
    (h : ∃ v, m.get? q = some v) : ∃ v, m'.get? q = some v := e ▸ h

theorem rest_put {m : Proven.Regs} {t : (r : Register) → Option (RegisterType r)}
    (h : ∀ r, Kept r → m.get? r = t r) (q : Register) (v : RegisterType q) (w : q ∈ written) :
    ∀ r, Kept r → (m.insert q v).get? r = t r := fun r k => by
  rw [Std.ExtDHashMap.get?_insert, dif_neg]
  · exact h r k
  · intro e
    exact k ((beq_iff_eq.1 e) ▸ w)

/-- A write of a register that the record does not hold. -/
theorem Body.put {u a} (h : Body u a) (r : Register) (v : RegisterType r)
    (hr : r = .PC ∨ r = .nextPC ∨ r = .minstret_increment) :
    Body { u with regs := u.regs.insert r v } a := by
  have xs : Proven.xpresent (u.regs.insert r v) := Proven.xpresent_insert h.mach.xs
  have x : ∀ i, xval (u.regs.insert r v) i = a.x i := fun i => by
    rw [Proven.xval_insert_other (by rcases hr with h | h | h <;> subst h <;> decide)]
    exact h.x i
  rcases hr with e | e | e <;> subst e <;>
    refine ⟨⟨?_, ?_, ?_, ?_, h.mach.mie0, h.mach.mprv, h.mach.sxl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, xs⟩, x, h.mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rest_put h.rest _ _ (by decide)
      | (simp [Std.ExtDHashMap.get?_insert]; done)
      | exact still (get_put _ _ _ _ (by decide)) h.nextPC
      | exact (get_put _ _ _ _ (by decide)).trans h.mcounteren
      | exact (get_put _ _ _ _ (by decide)).trans h.minstret
      | exact still (get_put _ _ _ _ (by decide)) h.mach.minstret
      | exact still (get_put _ _ _ _ (by decide)) h.mach.mideleg
      | exact still (get_put _ _ _ _ (by decide)) h.mach.mip
      | exact still (get_put _ _ _ _ (by decide)) h.mach.mie
      | exact still (get_put _ _ _ _ (by decide)) h.mach.sig_meip
      | exact still (get_put _ _ _ _ (by decide)) h.mach.sig_seip
      | exact h.mach.misa.of (get_put _ _ _ _ (by decide))
      | (rw [get_put _ _ _ _ (by decide)]; keep h)
      | (simp [Std.ExtDHashMap.get?_insert]; keep h)

theorem Body.gpr {u a} (h : Body u a) (i : Fin 32) (v : BitVec 64) :
    Body { u with regs := xset u.regs i v } { a with x := upd a.x i v } := by
  have xs : Proven.xpresent (xset u.regs i v) := by
    unfold Proven.xset; split <;> first | exact h.mach.xs | exact Proven.xpresent_insert h.mach.xs
  have x : ∀ j, xval (xset u.regs i v) j = upd a.x i v j := fun j => by
    rw [Proven.xval_xset]; unfold upd; rw [h.x j]
  refine ⟨⟨?_, ?_, ?_, ?_, h.mach.mie0, h.mach.mprv, h.mach.sxl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, xs⟩, x, h.mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | exact fun r k => (get_xset _ _ _ _ k.not_x).trans (h.rest r k)
      | exact still (get_xset _ _ _ _ (by decide)) h.nextPC
      | exact (get_xset _ _ _ _ (by decide)).trans h.mcounteren
      | exact (get_xset _ _ _ _ (by decide)).trans h.minstret
      | exact still (get_xset _ _ _ _ (by decide)) h.mach.minstret
      | exact still (get_xset _ _ _ _ (by decide)) h.mach.mideleg
      | exact still (get_xset _ _ _ _ (by decide)) h.mach.mip
      | exact still (get_xset _ _ _ _ (by decide)) h.mach.mie
      | exact still (get_xset _ _ _ _ (by decide)) h.mach.sig_meip
      | exact still (get_xset _ _ _ _ (by decide)) h.mach.sig_seip
      | exact h.mach.misa.of (get_xset _ _ _ _ (by decide))
      | (rw [get_xset _ _ _ _ (by decide)]; keep h)
      | (simp only [get_xset _ _ _ _ (show Register.minstret ∉ Proven.xregs by decide),
          get_xset _ _ _ _ (show Register.mideleg ∉ Proven.xregs by decide),
          get_xset _ _ _ _ (show Register.mip ∉ Proven.xregs by decide),
          get_xset _ _ _ _ (show Register.mie ∉ Proven.xregs by decide),
          get_xset _ _ _ _ (show Register.sig_meip ∉ Proven.xregs by decide),
          get_xset _ _ _ _ (show Register.sig_seip ∉ Proven.xregs by decide),
          get_xset _ _ _ _ (show Register.nextPC ∉ Proven.xregs by decide)]; keep h)

theorem Body.store {u a} (h : Body u a) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Body { u with mem := m } { a with mem := m } :=
  ⟨⟨h.mach.priv, h.mach.hart, h.mach.misa, h.mach.mstatus, h.mach.mie0, h.mach.mprv, h.mach.sxl,
    h.mach.mcountinhibit, h.mach.minstretcfg, h.mach.minstret, h.mach.mideleg, h.mach.mip,
    h.mach.mie, h.mach.sig_meip, h.mach.sig_seip, h.mach.elp, h.mach.mseccfg, h.mach.htif,
    h.mach.pma, h.mach.xs⟩, h.x, rfl, h.mscratch, h.mtvec, h.medeleg, h.mideleg, h.satp,
    h.senvcfg, h.mepc, h.mcause, h.mtval, h.mtime, h.mtimecmp, h.cfg, h.pa, h.menvcfg, h.tlb,
    h.mip, h.mie, h.mcounteren, h.minstret, h.nextPC, h.rest⟩

/- One lemma for each register of the record. -/
set_option hygiene false in
macro "write1" q:ident : tactic => `(tactic| (
  have xs : Proven.xpresent (u.regs.insert $q v) := Proven.xpresent_insert h.mach.xs
  have x : ∀ i, xval (u.regs.insert $q v) i = a.x i := fun i => by
    rw [Proven.xval_insert_other (by decide)]; exact h.x i
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, xs⟩,
    x, h.mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
    | exact rest_put h.rest _ _ (by decide)
    | assumption | exact h.mach.mie0 | exact h.mach.mprv | exact h.mach.sxl
    | (simp [Std.ExtDHashMap.get?_insert]; done)
    | exact still (get_put _ _ _ _ (by decide)) h.nextPC
    | exact (get_put _ _ _ _ (by decide)).trans h.mcounteren
    | exact (get_put _ _ _ _ (by decide)).trans h.minstret
    | exact still (get_put _ _ _ _ (by decide)) h.mach.minstret
    | exact still (get_put _ _ _ _ (by decide)) h.mach.mideleg
    | exact still (get_put _ _ _ _ (by decide)) h.mach.mip
    | exact still (get_put _ _ _ _ (by decide)) h.mach.mie
    | exact still (get_put _ _ _ _ (by decide)) h.mach.sig_meip
    | exact still (get_put _ _ _ _ (by decide)) h.mach.sig_seip
    | exact h.mach.misa.of (get_put _ _ _ _ (by decide))
    | (rw [get_put _ _ _ _ (by decide)]; keep h)
    | (simp [Std.ExtDHashMap.get?_insert]; keep h)))

theorem Body.w_tlb {u a} (h : Body u a) (v : RegisterType Register.tlb) :
    Body { u with regs := u.regs.insert .tlb v } { a with tlb := v } := by write1 Register.tlb
theorem Body.w_mip {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mip v } { a with mip := v } := by
  have mi : (u.regs.insert .mip v).get? .mip = some v := by simp [Std.ExtDHashMap.get?_insert]
  write1 Register.mip
theorem Body.w_mie {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mie v } { a with mie := v } := by
  have mi : (u.regs.insert .mie v).get? .mie = some v := by simp [Std.ExtDHashMap.get?_insert]
  write1 Register.mie
theorem Body.w_mscratch {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mscratch v } { a with mscratch := v } := by write1 Register.mscratch
theorem Body.w_mtvec {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mtvec v } { a with mtvec := v } := by write1 Register.mtvec
theorem Body.w_medeleg {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .medeleg v } { a with medeleg := v } := by write1 Register.medeleg
theorem Body.w_mideleg {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mideleg v } { a with mideleg := v } := by
  have mi : (u.regs.insert .mideleg v).get? .mideleg = some v := by
    simp [Std.ExtDHashMap.get?_insert]
  write1 Register.mideleg
theorem Body.w_satp {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .satp v } { a with satp := v } := by write1 Register.satp
theorem Body.w_senvcfg {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .senvcfg v } { a with senvcfg := v } := by
  have h : Body u { a with senvcfg := a.senvcfg } := h
  write1 Register.senvcfg
theorem Body.w_minstret {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .minstret v } { a with minstret := v } := by
  have mi : (u.regs.insert .minstret v).get? .minstret = some v := by
    simp [Std.ExtDHashMap.get?_insert]
  write1 Register.minstret
theorem Body.w_mcounteren {u a} (h : Body u a) (v : BitVec 32) :
    Body { u with regs := u.regs.insert .mcounteren v } { a with mcounteren := v } := by
  write1 Register.mcounteren
theorem Body.w_mepc {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mepc v } { a with mepc := v } := by write1 Register.mepc
theorem Body.w_mtimecmp {u a} (h : Body u a) (v : BitVec 64) :
    Body { u with regs := u.regs.insert .mtimecmp v } { a with mtimecmp := v } := by write1 Register.mtimecmp
theorem Body.w_cfg {u a} (h : Body u a) (v : Vector (BitVec 8) 64) :
    Body { u with regs := u.regs.insert .pmpcfg_n v } { a with cfg := v } := by write1 Register.pmpcfg_n
theorem Body.w_pa {u a} (h : Body u a) (v : Vector (BitVec 64) 64) :
    Body { u with regs := u.regs.insert .pmpaddr_n v } { a with pa := v } := by write1 Register.pmpaddr_n
theorem Body.w_mstatus {u a} (h : Body u a) (v : BitVec 64) (mie : _get_Mstatus_MIE v = 0#1)
    (mprv : _get_Mstatus_MPRV v = 0#1) (sxl : _get_Mstatus_SXL v = 2#2) :
    Body { u with regs := u.regs.insert .mstatus v } { a with m := v } := by
  have ms : (u.regs.insert .mstatus v).get? .mstatus = some v := by
    simp [Std.ExtDHashMap.get?_insert]
  write1 Register.mstatus

/-- What a fetch of the word `w` at `a.pc` needs. -/
structure Fetch (B : Nat) (a : A) (w : BitVec 32) : Prop where
  box : ∃ k, ∃ h : k < boxCode.length, CodeAt a.mem B ∧ a.pc = BitVec.ofNat 64 (B + 4 * k) ∧
    w = boxCode[k]
  align : a.pc.toNat % 4 = 0
  low : 0x80000000 ≤ a.pc.toNat
  top : a.pc.toNat + 4 ≤ 0x100000000
  b0 : a.mem[a.pc.toNat]? = some (w.extractLsb' 0 8)
  b1 : a.mem[a.pc.toNat + 1]? = some (w.extractLsb' 8 8)
  b2 : a.mem[a.pc.toNat + 2]? = some (w.extractLsb' 16 8)
  b3 : a.mem[a.pc.toNat + 3]? = some (w.extractLsb' 24 8)
  pmp : ∀ u : St, u.regs.get? .pmpcfg_n = some a.cfg → u.regs.get? .pmpaddr_n = some a.pa →
    PmpFree u a.pc 4 (.InstructionFetch ())
  long : isRVC (w.setWidth 16) = false
  /-- box.S's word 43 (`sd t1, 0(t0)`): t0 is the timer's address -/
  timer : w = 0x0062b023#32 → a.x 5 = 0x2004000#64

/-- `Fine`, from the record: what `u` holds is known from `a` -/
def RdyAt (i : instruction) (a : A) : Prop :=
  ∀ E : List Register, Register.x6 ∉ E → ∀ u : St, Body u a → u.regs.get? .PC = some a.pc →
    u.regs.get? .nextPC = some (BitVec.addInt a.pc 4) → ∃ E', ClockSteps.Ready E u a.m i E'

/-- `RdyAt` for the forms that need no fact about the values -/
macro "ready" : tactic => `(tactic| (
  intro E t1 u h hpc hnpc
  first
    | exact ⟨_, .lui _ _⟩
    | exact ⟨_, .auipc _ _ _ hpc⟩
    | exact ⟨_, .addi _ _ _ (.inr t1)⟩
    | exact ⟨_, .add _ _ _ (.inr t1) (.inr t1)⟩
    | exact ⟨_, .srli _ _ _ (.inr t1)⟩
    | exact ⟨_, .slli _ _ _ (.inr t1)⟩
    | exact ⟨_, .csrr_mscratch _ _ h.mscratch⟩
    | exact ⟨_, .csrr_mepc _ _ h.mepc⟩
    | exact ⟨_, .csrr_mcause _ _ h.mcause⟩
    | exact ⟨_, .csrr_mtval _ _ h.mtval⟩
    | exact ⟨_, .sfence _ h.tlb⟩))

/-- One step of our code, as a change of the record: `execute` in the very state it runs in. -/
theorem run1_at {B : Nat} {s : St} {a b : A} (r : Rep s a) {w : BitVec 32} {i : instruction}
    (c : Fetch B a w)
    (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (rdy : RdyAt i a)
    (exec : ∃ t, execute i (next s a.pc) = .ok (.Retire_Success ()) t ∧
      Body t { b with minstret := a.minstret } ∧
      t.regs.get? .nextPC = some b.pc ∧
      t.regs.get? .minstret_increment = (next s a.pc).regs.get? .minstret_increment)
    (count : b.minstret = a.minstret + 1 := by rfl)
    (ahead : straight i = true → b.pc = BitVec.addInt a.pc 4 := by intro _; rfl) :
    ∃ s', Did B s s' ∧ Rep s' b := by
  obtain ⟨t, e, body, npc, mi⟩ := exec
  have mi' : t.regs.get? .minstret_increment = some true := by
    rw [mi]; unfold next; simp [Std.ExtDHashMap.get?_insert]
  have hrv := body.minstret
  have code : Code s a.pc w := ⟨c.align, c.low, c.top, r.1.mem ▸ c.b0, r.1.mem ▸ c.b1,
    r.1.mem ▸ c.b2, r.1.mem ▸ c.b3, c.pmp s r.1.cfg r.1.pa, c.long⟩
  have step := step_way r.1.mach code r.2 dec plain e body.mach.hart npc hrv mi'
  obtain ⟨k, hk, codeAt, hp, hw⟩ := c.box
  have fine : ClockSteps.Fine i (next s a.pc) a.m := fun E _ t1 => by
    have h0 := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
      (by simp)
    exact rdy E t1 (next s a.pc) h0 (by unfold next; simp [Std.ExtDHashMap.get?_insert, r.2])
      (by unfold next; simp [Std.ExtDHashMap.get?_insert])
  refine ⟨_, ⟨⟨0, false, false, step⟩, k, hk, i, a.m, r.1.mem ▸ codeAt, hp ▸ r.2, r.1.mach,
    hp ▸ hw ▸ code, hw ▸ dec, plain, hp ▸ fine, fun h => ⟨?_, ?_⟩,
    fun e => (r.1.x 5).trans (c.timer (hw.trans e))⟩, ?_⟩
  · simp [Std.ExtDHashMap.get?_insert, ahead h, ← hp]
  · exact ((body.put .PC b.pc (by simp)).w_minstret (a.minstret + 1)).mach.priv
  have done := (body.put .PC b.pc (by simp)).w_minstret (a.minstret + 1)
  rw [← count] at done
  rw [← count]
  refine ⟨done, ?_⟩
  simp [Std.ExtDHashMap.get?_insert]

theorem run1 {B : Nat} {s : St} {a b : A} (r : Rep s a) {w : BitVec 32} {i : instruction}
    (c : Fetch B a w)
    (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (rdy : RdyAt i a)
    (exec : ∀ u : St, Body u a → u.regs.get? .PC = some a.pc →
      u.regs.get? .nextPC = some (BitVec.addInt a.pc 4) →
      ∃ t, execute i u = .ok (.Retire_Success ()) t ∧
        Body t { b with minstret := a.minstret } ∧ t.regs.get? .nextPC = some b.pc ∧
        t.regs.get? .minstret_increment = u.regs.get? .minstret_increment)
    (count : b.minstret = a.minstret + 1 := by rfl)
    (ahead : straight i = true → b.pc = BitVec.addInt a.pc 4 := by intro _; rfl) :
    ∃ s', Did B s s' ∧ Rep s' b := by
  have h0 := (r.1.put .minstret_increment true (by simp)).put .nextPC (BitVec.addInt a.pc 4)
    (by simp)
  exact run1_at r c dec plain rdy (exec (next s a.pc) h0
    (by unfold next; simp [Std.ExtDHashMap.get?_insert, r.2])
    (by unfold next; simp [Std.ExtDHashMap.get?_insert])) count ahead

/-- The record after an instruction that writes nothing. -/
abbrev A.next (a : A) : A :=
  { a with pc := BitVec.addInt a.pc 4, minstret := a.minstret + 1 }
/-- After an instruction that writes register `rd`. -/
abbrev A.set (a : A) (rd : BitVec 5) (v : BitVec 64) : A :=
  { a with pc := BitVec.addInt a.pc 4, x := upd a.x rd.toFin v, minstret := a.minstret + 1 }

theorem A.pc_body {u : St} {a : A} {p : BitVec 64} (h : Body u a) : Body u { a with pc := p } :=
  ⟨h.mach, h.x, h.mem, h.mscratch, h.mtvec, h.medeleg, h.mideleg, h.satp, h.senvcfg, h.mepc,
    h.mcause, h.mtval, h.mtime, h.mtimecmp, h.cfg, h.pa, h.menvcfg, h.tlb, h.mip, h.mie, h.mcounteren, h.minstret, h.nextPC, h.rest⟩

section
variable {B : Nat} {s : St} {a : A} (r : Rep s a) {w : BitVec 32} (c : Fetch B a w) {i : instruction}
  (dec : ∀ u : St, Mach u a.m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
include r c dec plain

theorem run_gpr (rd : BitVec 5) (v : BitVec 64)
    (exec : ∀ u : St, Body u a → u.regs.get? .PC = some a.pc →
      execute i u = .ok (.Retire_Success ()) { u with regs := xset u.regs rd.toFin v })
    (rdy : RdyAt i a := by ready) :
    ∃ s', Did B s s' ∧ Rep s' (a.set rd v) := by
  refine run1 r c dec plain rdy (fun u h hpc hnpc => ⟨_, exec u h hpc,
    A.pc_body (h.gpr rd.toFin v), ?_, ?_⟩)
  · exact (get_xset _ _ _ _ (by decide)).trans hnpc
  · exact get_xset _ _ _ _ (by decide)

theorem run_same (exec : ∀ u : St, Body u a → execute i u = .ok (.Retire_Success ()) u)
    (rdy : RdyAt i a := by ready) :
    ∃ s', Did B s s' ∧ Rep s' a.next :=
  run1 r c dec plain rdy (fun u h _ hnpc => ⟨u, exec u h, A.pc_body h, hnpc, rfl⟩)

/-- After a write of one register of the model. -/
theorem run_reg (q : Register) (v : RegisterType q) (b : A) (hb : b.pc = BitVec.addInt a.pc 4)
    (hq : q ≠ .nextPC ∧ q ≠ .minstret_increment)
    (body : ∀ u : St, Body u a → Body { u with regs := u.regs.insert q v } { b with minstret := a.minstret })
    (exec : ∀ u : St, Body u a →
      execute i u = .ok (.Retire_Success ()) { u with regs := u.regs.insert q v })
    (count : b.minstret = a.minstret + 1 := by rfl)
    (rdy : RdyAt i a := by ready) :
    ∃ s', Did B s s' ∧ Rep s' b := by
  refine run1 (b := b) (count := count) (ahead := fun _ => hb) r c dec plain rdy (fun u h _ hnpc => ⟨_, exec u h, body u h, ?_, ?_⟩)
  · rw [hb]; exact (get_put _ _ _ _ hq.1).trans hnpc
  · exact get_put _ _ _ _ hq.2

end

end Restricted
