/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE WORDS of the statements about leanbox/kernel.S. The main statements are in Headline.lean.
The processor is the Sail model. The disk and the serial line are not in it, so a call of a driver is
one step that is assumed to do what its contract says. -/
import Restricted.WayJoin
import Box.Nano

namespace Restricted.Kernel
open LeanRV64D LeanRV64D.Functions Sail Box

/-- where the linker put things, and the bytes of the system as loaded -/
structure Image where
  (start run decide decideEnd blkInit blkIo putn stop killed panic : BitVec 64)
  (inbuf outbuf blockbuf P work workTop queue queueEnd : BitVec 64)
  code : List (Nat × BitVec 8)
  /-- how many ranges the system was built with, to read and to write together -/
  ranges : Nat

/-- the processor and memory, the disk, what the serial line has shown, and how often the loop
has entered the box (the time that the disk's contract is given) -/
structure Mc where
  (s : St) (disk : Disk) (out : List UInt8) (round : Nat)

def window : Nat := 0x80400000
def winSize : Nat := 0x10000
def pc (s : St) : Option (BitVec 64) := s.regs.get? .PC
def reg (s : St) (j : Fin 32) : BitVec 64 := Proven.xval s.regs j
/-- OUR code is at `a`: in Machine mode. The program may jump to any address; then it is not. -/
def atM (s : St) (a : BitVec 64) : Prop := pc s = some a ∧ s.regs.get? .cur_privilege = some .Machine
def Holds (s : St) (a : Nat) (l : List UInt8) : Prop :=
  ∀ (i : Nat) (h : i < l.length), s.mem[a + i]? = some (l[i]).toBitVec
/-- the bytes from `a` up to `b` exist (in the model a read of an absent byte is an error) -/
def Present (s : St) (a b : Nat) : Prop := ∀ i : Nat, a ≤ i → i < b → (s.mem[i]?).isSome = true
def SameOutside (s s' : St) (areas : List (Nat × Nat)) : Prop :=
  ∀ a, (∀ r ∈ areas, a < r.1 ∨ r.2 ≤ a) → s'.mem[a]? = s.mem[a]?

/-- a call that returns as the calling convention says: to `ra`, with sp, gp, tp, s0..s11 and all
registers that are not x registers as before (but pc, nextPC and the count of instructions) -/
structure Returns (s s' : St) : Prop where
  back : pc s' = some (reg s 1)
  saved : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], reg s' j = reg s j
  csr : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
    r ≠ .minstret_increment →
    s'.regs.get? r = s.regs.get? r
  /-- no register goes away -/
  there : ∀ r, s.regs.contains r = true → s'.regs.contains r = true
  /-- no byte of memory goes away -/
  bytes : ∀ a : Nat, (s.mem[a]?).isSome = true → (s'.mem[a]?).isSome = true

/- The three contracts of the drivers. ASSUMED. -/

/-- blk_init: leaves the number of blocks in s11; touches only its queue -/
structure InitDoes (I : Image) (blocks : UInt64) (x y : Mc) : Prop where
  ret : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    reg y.s j = reg x.s j
  back : pc y.s = some (reg x.s 1)
  csr : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
    r ≠ .minstret_increment →
    y.s.regs.get? r = x.s.regs.get? r
  there : ∀ r, x.s.regs.contains r = true → y.s.regs.contains r = true
  bytes : ∀ a : Nat, (x.s.mem[a]?).isSome = true → (y.s.mem[a]?).isSome = true
  blocks : (reg y.s 27).toNat = blocks.toNat
  mem : SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat)]
  rest : y.disk = x.disk ∧ y.out = x.out ∧ y.round = x.round

/-- the driver is asked only for a read (a0 = 0) or a write (a0 = 1) of a block of the disk -/
def Asked (blocks : UInt64) (x : Mc) : Prop :=
  (reg x.s 10 = 0 ∨ reg x.s 10 = 1) ∧ (reg x.s 11).toNat < blocks.toNat

/-- blk_io(a0 = 0 read / 1 write, a1 = block): changes only its queue and, on a read, blockbuf -/
structure IoGives (I : Image) (v : Driver) (x y : Mc) : Prop where
  ret : Returns x.s y.s
  read : reg x.s 10 = 0 →
    y.disk = x.disk ∧
    SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat),
      (I.blockbuf.toNat, I.blockbuf.toNat + 512)] ∧
    match v.read (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 with
    | some b => reg y.s 10 = 0 ∧ Holds y.s I.blockbuf.toNat b.toList
    | none => reg y.s 10 ≠ 0
  write : reg x.s 10 ≠ 0 →
    SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat)] ∧
    ∀ b : Block, Holds x.s I.blockbuf.toNat b.toList →
      let r := v.write (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 b
      y.disk = r.1 ∧ (reg y.s 10 = 0 ↔ r.2 = true)
  rest : y.out = x.out ∧ y.round = x.round

/-- nothing is assumed of a call that was not asked for as above: `y` may then be anything -/
def IoDoes (I : Image) (v : Driver) (blocks : UInt64) (x y : Mc) : Prop :=
  Asked blocks x → IoGives I v x y

/-- putn(a0 = address, a1 = how many): shows those bytes; changes no memory -/
structure PutDoes (x y : Mc) : Prop where
  ret : Returns x.s y.s
  mem : y.s.mem = x.s.mem
  out : ∃ l : List UInt8, l.length = (reg x.s 11).toNat ∧ Holds x.s (reg x.s 10).toNat l ∧
    y.out = x.out ++ l
  rest : y.disk = x.disk ∧ y.round = x.round

/-- the registers that the clock moves -/
def clocked (s : St) (mtime mcycle mip mtimecmp : BitVec 64) : St :=
  { s with regs :=
      ((((s.regs.insert .mtime mtime).insert .mcycle mcycle).insert .mip mip).insert .mtimecmp
        mtimecmp) }

/-- one step of the whole machine -/
inductive Step (I : Image) (v : Driver) (blocks : UInt64) : Mc → Mc → Prop where
  | cpu (x : Mc) (s' : St) (h : StepTo x.s s')
      (not_driver : ∀ d ∈ [I.blkInit, I.blkIo, I.putn], ¬ atM x.s d)
      (round : Nat) (counts : atM x.s I.run → round = x.round + 1)
      (keeps : ¬ atM x.s I.run → round = x.round) :
      Step I v blocks x { x with s := s', round := round }
  | init (x y : Mc) (at_ : atM x.s I.blkInit) (h : InitDoes I blocks x y) : Step I v blocks x y
  | io (x y : Mc) (at_ : atM x.s I.blkIo) (h : IoDoes I v blocks x y) : Step I v blocks x y
  | put (x y : Mc) (at_ : atM x.s I.putn) (h : PutDoes x y) : Step I v blocks x y
  /-- time passes while the program runs: `mtime`, `mcycle`, `mip`, `mtimecmp` take ANY values. This has the
  model's `tick_clock` (`tick_is_time`) and any interrupt bit. In Machine mode the clock stands
  still: NOT covered. -/
  | time (x : Mc) (user : x.s.regs.get? .cur_privilege = some .User) (mtime mcycle mip mtimecmp : BitVec 64) :
      Step I v blocks x { x with s := clocked x.s mtime mcycle mip mtimecmp }

inductive Reach (I : Image) (v : Driver) (blocks : UInt64) (x : Mc) : Mc → Prop where
  | here : Reach I v blocks x x
  | more (y z : Mc) : Reach I v blocks x y → Step I v blocks y z → Reach I v blocks x z

/-- ASSUMED, the one link to nano: its code for Box/Program.lean, called at `decide` with an input
as built here, returns the bytes that the Lean function `m` gives; the call is deterministic, and
until it first comes back to `ra` it can always step, stays in Machine mode and the program counter
stays in decide's code.
The premises are those of nano's `StartCorrect`, but for one: nano's theorem has ONE memory region,
from 0x80000000; here the one region begins at 0, because box.S writes the timer.
At most 2 ranges: with 3 the input at `inbuf` (440 + 16 bytes a range) runs into `outbuf`, 480 bytes
above it, and nano's theorem needs them apart. -/
def NanoDoes (I : Image) : Prop :=
  ∀ (s : St) (u : Setup) (p : List UInt64), p.length = 50 →
    u.read.length + u.write.length ≤ 2 → Mach s 0x0000000A00000000#64 →
    Present s I.work.toNat I.workTop.toNat → Present s I.outbuf.toNat (I.outbuf.toNat + 64) →
    (reg s 1).toNat < I.inbuf.toNat →
    /- where to return: in RAM, below decide's code -/
    0x80000000 ≤ (reg s 1).toNat → (reg s 1).toNat + 4 ≤ I.decide.toNat →
    (∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8) →
    (∃ a, s.regs.get? .pmpaddr_n = some a) → (∀ c ∈ I.code, s.mem[c.1]? = some c.2) →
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

/-- the registers that box.S saves, at the start: pc = window, sp = its end, all else 0 -/
def regs0 : List UInt64 :=
  ((List.replicate 50 0).set 0 window.toUInt64).set 2 (window + winSize).toUInt64

/-- `s` with `menvcfg` 0, as it is after the system's start code -/
def noMenv (s : St) : St := { s with regs := s.regs.insert .menvcfg 0#64 }

/-- the full processor: the one `misa` value with every extension this code may use -/
def fullMisa (misa : BitVec 64) : Prop := misa = 0x800000000014112F#64

/-- the state after a reset, with the system and a program loaded, on a processor whose `misa`
is in `F`. Whatever `F` is, `machine` asks `MisaOk`. -/
structure BootFor (F : BitVec 64 → Prop) (I : Image) (u : Setup) (program : List UInt8) (x : Mc) :
    Prop where
  misa : ∃ misa, x.s.regs.get? .misa = some misa ∧ F misa
  /-- `menvcfg` is the firmware's: any value of its named fields. The system writes 0 itself. -/
  menv : ∃ o, x.s.regs.get? .menvcfg = some o ∧ o &&& menvWpri = 0#64
  /-- Machine mode, the registers that box.S needs are there (`Rep`), MPP a legal mode. The bits
  of mstatus that nothing can write (`keptMask`) are as after a reset. -/
  machine : ∃ a, Rep (noMenv x.s) a ∧ (∀ i < 64, a.cfg[i]! = 0#8) ∧
    _get_Mstatus_MPP (a.m &&& 18446744073709551607#64) ≠ 2#2 ∧
    a.m &&& keptMask = 0x0000000A00000000#64
  hart0 : x.s.regs.get? .mhartid = some 0#64
  at_start : pc x.s = some I.start
  code : ∀ c ∈ I.code, x.s.mem[c.1]? = some c.2
  input : Holds x.s I.inbuf.toNat (encode { u with blocks := 0 } regs0)
  window : program.length = winSize ∧ Holds x.s Kernel.window program
  devices : DevicesOutside Kernel.window (Kernel.window + winSize) x.s
  fresh : x.out = [] ∧ x.round = 0
  /-- the memory that the kernel uses is there -/
  ram : Present x.s 0x80000000 0x82000000

/-- the state after a reset of the full processor, with the system and a program loaded -/
abbrev Boot := BootFor fullMisa

theorem noMenv_get (s : St) (q : Register) (h : Register.menvcfg ≠ q) :
    (noMenv s).regs.get? q = s.regs.get? q := get_put _ _ _ _ h

/-- every such start is one of a processor with C, M, S, U: `Rep` asks it already -/
theorem BootFor.ok {F I u program} {x : Mc} (b : BootFor F I u program x) :
    BootFor MisaOk I u program x := by
  obtain ⟨a, r, _⟩ := b.machine
  have m : HasMisa x.s := r.1.mach.misa.of (noMenv_get x.s .misa (by decide)).symm
  exact { b with misa := m }

/-- a register that is there after the start code's write was there at reset -/
theorem BootFor.has {F I u program} {x : Mc} (b : BootFor F I u program x) (r : Register)
    (c : (noMenv x.s).regs.contains r = true) : x.s.regs.contains r = true := by
  by_cases h : Register.menvcfg = r
  · subst h
    obtain ⟨o, e, -⟩ := b.menv
    rw [Std.ExtDHashMap.contains_eq_isSome_get?, e]; rfl
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c ⊢
  rwa [noMenv_get _ _ h] at c

/-- what the rights must be for this kernel -/
structure Fits (I : Image) (u : Setup) : Prop where
  window : u.start = Kernel.window.toUInt64 ∧ u.length = winSize.toUInt64
  /-- as many ranges as the system was built with: it passes `decide` an input of that length -/
  count : u.read.length + u.write.length = I.ranges

/-- where a round of the loop ends: at the top again, or where the run ends -/
def Arrived (I : Image) (s : St) : Prop := atM s I.run ∨ atM s I.stop ∨ atM s I.killed

/-- the saved registers with the result in a0 (x10), and the pc (word 0) past the ecall -/
def answerP (r : List UInt64) (v : UInt64) : List UInt64 := (r.set 10 v).set 0 (r.getD 0 0 + 4)

end Restricted.Kernel
