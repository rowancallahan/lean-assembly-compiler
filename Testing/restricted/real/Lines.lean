/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The lines of the three driver contracts (Restricted/Kernel.lean), computed on dumps of a real
run. `Claim.lean` proves that these lines are the contracts. No imports: this is compiled. -/
namespace Real

/-- the machine as dumped: x0..x31, pc, the other registers by name, memory from 0x80000000, the
disk, what the serial line has shown -/
structure Dump where
  x : Array UInt64
  pc : UInt64
  csr : List (String × UInt64)
  ram : ByteArray
  disk : ByteArray
  out : ByteArray

def base : Nat := 0x80000000

def xnames : List String := ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "fp", "s1", "a0", "a1",
  "a2", "a3", "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
  "t3", "t4", "t5", "t6"]

/-- move with time -/
def clocks : List String := ["mcycle", "cycle", "time", "mip"]
/-- the instruction counters: the contracts leave `minstret` out -/
def counters : List String := ["minstret", "instret"]

def Dump.reg (d : Dump) (j : Nat) : UInt64 := d.x[j]!
def Dump.named (d : Dump) (n : String) : Option UInt64 := d.csr.lookup n

def savedRegs : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26]

def keptX (a b : Dump) (l : List Nat) : Bool := l.all fun j => b.reg j == a.reg j
/-- every register that the stub shows, but the clocks and the counters -/
def keptCsr (a b : Dump) : Bool :=
  a.csr.map (·.1) == b.csr.map (·.1) &&
  (a.csr.zip b.csr).all fun (p, q) => clocks.contains p.1 || counters.contains p.1 || p.2 == q.2
def keptClock (a b : Dump) : Bool := clocks.all fun n => a.named n == b.named n

def same (a b : ByteArray) (i j : Nat) : Bool := decide (a.extract i j = b.extract i j)

/-- memory unchanged but in `[lo, hi)` and `[lo', hi')` (addresses), `lo ≤ hi ≤ lo' ≤ hi'` -/
def outside (a b : Dump) (lo hi lo' hi' : Nat) : Bool :=
  a.ram.size == b.ram.size && base ≤ lo && lo ≤ hi && hi ≤ lo' && lo' ≤ hi' && hi' ≤ base + a.ram.size &&
  same a.ram b.ram 0 (lo - base) && same a.ram b.ram (hi - base) (lo' - base) &&
  same a.ram b.ram (hi' - base) a.ram.size

structure Places where
  (blkInit blkIo putn queue queueEnd blockbuf : Nat)

def blockOf (d : ByteArray) (n : Nat) : ByteArray := d.extract (512 * n) (512 * n + 512)

def initLines (p : Places) (a b : Dump) : List (String × Bool) :=
  [ ("at: blk_init", a.pc.toNat == p.blkInit && a.named "priv" == some 3),
    ("ret: sp gp tp s0..s10 kept", keptX a b savedRegs),
    ("back: pc = ra", b.pc == a.reg 1),
    ("csr: kept, clocks aside", keptCsr a b),
    ("blocks: s11 = size of the disk", (b.reg 27).toNat == a.disk.size / 512),
    ("mem: only the queue", outside a b p.queue p.queueEnd p.queueEnd p.queueEnd),
    ("rest: disk unchanged", decide (a.disk = b.disk)),
    ("rest: screen unchanged", decide (a.out = b.out)) ]

def retLines (a b : Dump) : List (String × Bool) :=
  [ ("ret back: pc = ra", b.pc == a.reg 1),
    ("ret saved: sp gp tp s0..s11 kept", keptX a b (savedRegs ++ [27])),
    ("ret csr: kept, clocks aside", keptCsr a b) ]

def askedLine (p : Places) (a : Dump) : List (String × Bool) :=
  [ ("at: blk_io", a.pc.toNat == p.blkIo && a.named "priv" == some 3),
    ("asked: a0 is 0 or 1, the block is on the disk",
      (a.reg 10 == 0 || a.reg 10 == 1) && (a.reg 11).toNat < a.disk.size / 512) ]

def ioLines (p : Places) (a b : Dump) : List (String × Bool) :=
  let n := (a.reg 11).toNat
  askedLine p a ++ retLines a b ++
  (if a.reg 10 == 0 then
    [ ("read: disk unchanged", decide (a.disk = b.disk)),
      ("read mem: only queue and blockbuf",
        outside a b p.blockbuf (p.blockbuf + 512) p.queue p.queueEnd),
      ("read: a0 = 0 gives block a1 in blockbuf",
        b.reg 10 != 0 || (decide (b.ram.extract (p.blockbuf - base) (p.blockbuf - base + 512) = blockOf a.disk n)
          && (blockOf a.disk n).size == 512)) ]
  else
    [ ("write mem: only the queue", outside a b p.queue p.queueEnd p.queueEnd p.queueEnd),
      ("write: no other block changes",
        a.disk.size == b.disk.size && same a.disk b.disk 0 (512 * n) &&
        same a.disk b.disk (512 * n + 512) a.disk.size),
      ("write: a0 = 0 means the block is blockbuf",
        b.reg 10 != 0 || decide (blockOf b.disk n = a.ram.extract (p.blockbuf - base) (p.blockbuf - base + 512))),
      ("write: the disk holds whole blocks, blockbuf is in memory",
        512 * n + 512 ≤ a.disk.size && p.blockbuf + 512 ≤ base + a.ram.size && base ≤ p.blockbuf) ]) ++
  [ ("rest: screen unchanged", decide (a.out = b.out)) ]

def putLines (p : Places) (a b : Dump) : List (String × Bool) :=
  let at_ := (a.reg 10).toNat
  let len := (a.reg 11).toNat
  [ ("at: putn", a.pc.toNat == p.putn && a.named "priv" == some 3) ] ++ retLines a b ++
  [ ("mem: unchanged", decide (a.ram = b.ram)),
    ("out: the bytes are in memory", base ≤ at_ && at_ + len ≤ base + a.ram.size),
    ("out: exactly a1 bytes from a0 are added", decide (b.out = a.out ++ a.ram.extract (at_ - base) (at_ - base + len))),
    ("rest: disk unchanged", decide (a.disk = b.disk)) ]

def lines (p : Places) (call : String) (a b : Dump) : List (String × Bool) :=
  if call == "blk_init" then initLines p a b
  else if call == "blk_io" then ioLines p a b
  else if call == "putn" then putLines p a b
  else [("a known call", false)]

end Real
