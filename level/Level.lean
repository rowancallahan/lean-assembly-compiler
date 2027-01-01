-- SPDX-License-Identifier: GPL-2.0-only
/-! # The step into ring 3 and back, as the processor does it
Only what is needed: `iretq` in ring 0, and what the processor does by itself at a trap. 64-bit mode, one processor. Written from Intel's manual, by the numbers of its editions since 2023; the place stands at each rule, so that it can be checked by hand. No other file is needed to read this one.
Three answers: it goes on in a new state; a fault; or `unsaid`: a case that this file leaves out, because our tables never lead there. What we prove must show that `unsaid` does not come.
Compared with QEMU: level/run.py. Compared with sail-x86 by proofs: sail/README.md. -/
set_option autoImplicit false
namespace Level
/-! ## Memory -/
abbrev Mem := Nat → UInt8
/-- 8 bytes as a number, the low one first -/
def word (m : Mem) (a : Nat) : Nat := (List.range 8).foldr (fun i r => (m (a + i)).toNat + 256 * r) 0
/-- bit `i`, and the number in the `n` bits from `i` on -/
def bit (i a : Nat) : Bool := a / 2 ^ i % 2 = 1
def bits (i n a : Nat) : Nat := a / 2 ^ i % 2 ^ n
/-- 48-bit addresses: bits 47 to 63 are the same (volume 1, 3.3.7.1) -/
def canonical (a : Nat) : Bool := a < 2 ^ 47 ∨ (2 ^ 64 - 2 ^ 47 ≤ a ∧ a < 2 ^ 64)
/-- where a page table leads, and what it allows ring 3 -/
structure Page where
  (place : Nat) (user write exec : Bool)
deriving DecidableEq
/-- four levels of page tables (3A, 5.5): each entry must be present; what one of them forbids is forbidden.
**Two things that the processor does here are not in this function.** (1) It writes: bit 5 ("accessed") becomes 1 in each entry that it uses, and bit 6 ("dirty") in the last one at a write (3A, 5.8). It writes nothing if they are 1 already. (2) It is a fault if a bit is 1 that must be 0 (3A, 5.5.4). `quiet` says of an entry that neither can happen, and `closed` (Down.lean) asks it of every entry of our tables -/
def walk (m : Mem) : Nat → Nat → Nat → Page → Option Page
  | 0, _, _, _ => none
  | l + 1, t, a, p =>
    let e := word m (t + bits (12 + 9 * l) 9 a * 8)
    let q : Page := ⟨0, p.user && bit 2 e, p.write && bit 1 e, p.exec && !bit 63 e⟩
    let size := 2 ^ (12 + 9 * l)
    if !bit 0 e then none
    else if l = 0 ∨ (bit 7 e ∧ l ≤ 2) then some { q with place := bits 0 52 e / size * size + a % size }
    else walk m l (bits 12 40 e * 4096) a q
/-- an entry `e` of a table of level `l` (3 is the first, 0 the last one; `last`: it leads to a page) for which the processor has nothing to write and no fault to raise: it is marked as used, and if its page can be written, as written; no address goes over the `phys` bits that this processor has; and the bits that must be 0 are: bit 7 in the first level, and between 12 and the page in a page of 2 MiB or 1 GiB. (Pages of 1 GiB are not known to every processor, "not executable" only if EFER says so) -/
def quiet (phys l : Nat) (last write : Bool) (e : Nat) : Bool :=
  bit 5 e && (!last || !write || bit 6 e) && decide (bits 0 52 e < 2 ^ phys) && !(decide (l = 3) && bit 7 e) && (!last || decide (l = 0) || decide (bits 13 (9 * l - 1) e = 0))
def translate (m : Mem) (cr3 a : Nat) : Option Page := if canonical a then walk m 4 (bits 12 40 cr3 * 4096) a ⟨0, true, true, true⟩ else none
/-! ## The state -/
/-- the registers that decide what may be done. Neither `iretq` nor a trap changes them; each is loaded by an instruction that is a fault in ring 3 (3A, 6.9) -/
structure Rights where
  (cr0 cr3 cr4 efer sysenter : Nat)
  /-- the tables of segments and of gates: address, and the number of the last byte (3A, 3.5.1, 7.10) -/
  (gdt gdtLast idt idtLast : Nat)
  /-- the task state segment, as `ltr` has loaded it (3A, 10.2.4) -/
  (tss tssLast : Nat)
  /-- the local table of segments (0: there is none), and the switches for breakpoints -/
  (ldt dr7 : Nat)
  /-- no register, but a number of this processor: how many bits a real address has (volume 2A, CPUID, leaf 80000008) -/
  (phys : Nat)
deriving DecidableEq
/-- the five numbers that `iretq` takes from the stack and a trap puts there -/
structure Frame where
  (rip cs flags rsp ss : Nat)
deriving DecidableEq
/-- what is in a segment register: the number of the line that was loaded, and of this line the first address and the ring (3A, 3.4.3: the hidden part; it stays as it was loaded, even if the table changes) -/
structure Seg where
  (sel base ring : Nat)
deriving DecidableEq
structure Segs where
  (ds es fs gs : Seg)
deriving DecidableEq
/-- `U`: all other registers of the program. Neither `iretq` nor a trap touches them -/
structure State (U : Type) where
  at' : Frame
  others : U
  rights : Rights
  mem : Mem
  segs : Segs
variable {U : Type}
/-- the ring: the two low bits of the code segment's number (3A, 6.5) -/
def State.ring (s : State U) : Nat := s.at'.cs % 4
/-- `size` bytes at `a`, read by ring 0: all of them must be in the page tables -/
def State.there (s : State U) (a size : Nat) : Bool := (List.range size).all fun i => (translate s.mem s.rights.cr3 (a + i)).isSome
/-- the same, and ring 0 may write there: with WP in cr0 (ours is on) it may not write to a page that the page tables do not let it write -/
def State.writable (s : State U) (a size : Nat) : Bool := (List.range size).all fun i => (translate s.mem s.rights.cr3 (a + i)).any (·.write)
/-- 8 bytes at the address `a`, seen through the page tables -/
def State.read (s : State U) (a : Nat) : Nat := word (fun i => ((translate s.mem s.rights.cr3 i).map fun p => s.mem p.place).getD 0) a
/-- the bytes `l` are written at the address `a` and up -/
def State.write (s : State U) (a : Nat) (l : List UInt8) : State U :=
  let places := l.zipIdx.map fun (b, i) => ((translate s.mem s.rights.cr3 (a + i)).map (·.place), b)
  { s with mem := fun q => (places.lookup (some q)).getD (s.mem q) }
/-- a number as 8 bytes, the low one first -/
def bytes (v : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (v / 256 ^ i)
inductive Answer (U : Type) where
  | goes (s : State U)
  /-- fault `n` with this error code; nothing has changed -/
  | fault (n code : Nat)
  | unsaid
/-! ## Segments (3A, 3.4.5 and 5.2: only the kind, the ring, and whether it is there count in 64-bit mode) -/
/-- a line of the table of segments -/
def line (s : State U) (sel : Nat) : Nat := s.read (s.rights.gdt + sel / 8 * 8)
/-- the number `sel` names a line: bit 2 would mean a local table, and we have none; the line lies inside the table -/
def named (s : State U) (sel : Nat) : Bool := !bit 2 sel ∧ sel / 8 * 8 + 7 ≤ s.rights.gdtLast
def ringOf (d : Nat) : Nat := bits 45 2 d
def present (d : Nat) : Bool := bit 47 d
/-- a code segment; `conforming`: one that runs in the ring of the caller -/
def isCode (d : Nat) : Bool := bit 44 d ∧ bit 43 d
def conforming (d : Nat) : Bool := bit 42 d
/-- a data segment that can be written -/
def isData (d : Nat) : Bool := bit 44 d ∧ !bit 43 d ∧ bit 41 d
/-- the processor has marked it as used; if not, it would write into the table now -/
def marked (d : Nat) : Bool := bit 40 d
/-- 64-bit code: L is 1, D is 0 -/
def long (d : Nat) : Bool := bit 53 d ∧ !bit 54 d
/-- the error code that names a segment -/
def about (sel : Nat) : Nat := sel % 65536 / 4 * 4
/-! ## Flags (volume 1, 3.4.3) -/
/-- what `iretq` in ring 0 takes from the stack: CF PF AF ZF SF TF IF DF OF IOPL NT RF AC VIF VIP ID. Bit 1 is always 1 -/
def loaded (f : Nat) : Nat := (f &&& 0x3D7FD5) ||| 2
/-- at a trap through an interrupt gate TF, IF, NT, RF and VM become 0 (3A, 7.12.1.3, 7.14) -/
def entered (f : Nat) : Nat := f &&& 0x3CBCFF
/-! ## The way down: `iretq` in ring 0 (volume 2A, IRET; 3A, 6.8.6, 7.14.3) -/
def frameAt (s : State U) (a : Nat) : Frame := ⟨s.read a, s.read (a + 8) % 65536, s.read (a + 16), s.read (a + 24), s.read (a + 32) % 65536⟩
/-- the address is one, and the flags VIF and VIP, for which 64-bit mode has no use, are 0. (An address that is none: by the manual fault 13 in ring 0; QEMU goes there, and it faults in ring 3. So our code must look before) -/
def plain (f : Frame) : Bool := canonical f.rip ∧ bits 19 2 f.flags = 0
/-- code of the ring `r` may have what is in these registers, and none is empty. If not, `iretq` to an outer ring empties the register (3A, 6.8.6), and the numbers 1, 2 and 3, which are empty too, become 0; we never have such ones -/
def Segs.fit (g : Segs) (r : Nat) : Bool := [g.ds, g.es, g.fs, g.gs].all fun x => x.sel / 4 ≠ 0 ∧ r ≤ x.ring
/-- **what `iretq` does.** 13 is general protection, 11 "segment not present" -/
def iretq (s : State U) : Answer U :=
  if s.ring ≠ 0 then .unsaid                                                      -- in ring 3 it is an instruction of the program: `Own`
  else if bit 14 s.at'.flags then .fault 13 0                                     -- NT: a return to another task, there is none in 64-bit mode
  else if !s.there s.at'.rsp 40 then .unsaid
  else
    let f := frameAt s s.at'.rsp; let c := line s f.cs; let d := line s f.ss; let new := f.cs % 4
    if f.cs / 4 = 0 then .fault 13 0                                              -- the code segment: none
    else if !named s f.cs then .fault 13 (about f.cs)
    else if !s.there (s.rights.gdt + f.cs / 8 * 8) 8 then .unsaid
    else if !isCode c then .fault 13 (about f.cs)
    else if (if conforming c then new < ringOf c else ringOf c ≠ new) then .fault 13 (about f.cs)
    else if !present c ∧ long c then .fault 11 (about f.cs)
    else if !long c ∨ !marked c then .unsaid                                      -- 32-bit code, or L and D: we have no such segment. (L and D is a fault by the manual, QEMU goes there)
    else if f.ss / 4 = 0 then                                                     -- the stack segment: none, only for ring 0 to 2
      if new = 3 then .fault 13 0
      else if f.ss % 4 ≠ new then .unsaid                                         -- processors differ: Intel a fault, AMD goes on
      else if !plain f ∨ (s.ring < new ∧ !s.segs.fit new) then .unsaid else .goes { s with at' := { f with flags := loaded f.flags } }
    else if !named s f.ss then .fault 13 (about f.ss)
    else if !s.there (s.rights.gdt + f.ss / 8 * 8) 8 then .unsaid
    else if f.ss % 4 ≠ new ∨ !isData d ∨ ringOf d ≠ new then .fault 13 (about f.ss)
    else if !present d ∨ !marked d then .unsaid                                   -- we have no such segment. (Not present: fault 12 by the manual, 11 in QEMU)
    else if !plain f ∨ (s.ring < new ∧ !s.segs.fit new) then .unsaid
    else .goes { s with at' := { f with flags := loaded f.flags } }
/-! ## Loading ds, es, fs, gs (volume 2B, MOV; 3A, 3.4.4, 6.5, 6.6) -/
inductive Which where
  | ds | es | fs | gs
deriving DecidableEq
def Segs.put (g : Segs) (w : Which) (x : Seg) : Segs := match w with | .ds => { g with ds := x } | .es => { g with es := x } | .fs => { g with fs := x } | .gs => { g with gs := x }
/-- the first address in a line (for ds and es 64-bit mode does not use it) -/
def baseOf (d : Nat) : Nat := bits 16 24 d + bits 56 8 d * 2 ^ 24
/-- **`mov` of the number `x` to a segment register**: only the low 16 bits count; data, or code that can be read; of this ring, or a ring outside of it. With an empty number the register is empty: not said here, since the base of fs and gs then stays on some processors of AMD -/
def loadSeg (w : Which) (x : Nat) (s : State U) : Answer U :=
  let sel := x % 65536; let d := line s sel
  if sel / 4 = 0 then .unsaid
  else if !named s sel then .fault 13 (about sel)
  else if !s.there (s.rights.gdt + sel / 8 * 8) 8 then .unsaid
  else if !bit 44 d ∨ (isCode d ∧ !bit 41 d) then .fault 13 (about sel)
  else if !(isCode d ∧ conforming d) ∧ (ringOf d < s.ring ∨ ringOf d < sel % 4) then .fault 13 (about sel)
  else if !present d then .fault 11 (about sel)
  else if !marked d then .unsaid
  else .goes { s with segs := s.segs.put w ⟨sel, baseOf d, ringOf d⟩ }
/-- **`hlt`** in ring 0 (volume 2A, HLT): it waits. If something comes and returns, it goes on behind it -/
def halt (s : State U) : State U := { s with at' := { s.at' with rip := s.at'.rip + 1 } }
/-! ## Once, at the start: what each register must be given (3A, 2.5, 2.2.1, 5.1; volume 2B, MOV; 2D, WRMSR). All in ring 0 and 64-bit mode
After `mov` to cr0, cr3, cr4 and dr7 six flags may be anything (CF PF AF ZF SF OF; 2B, MOV). Here they stay as they were: so nothing behind such a `mov` may look at them, and our code does not. Each rule says which values are a fault, and says nothing (`.unsaid`) of a value whose meaning depends on the processor. -/
/-- `cli` (volume 2A) -/
def cli (s : State U) : State U := { s with at' := { s.at' with flags := s.at'.flags &&& 0x3FFDFF } }
/-- `lgdt`, `lidt`: at the address `a` lie 2 bytes, the number of the last byte of the table, and 8 bytes, its address -/
def loadTable (idt : Bool) (a : Nat) (s : State U) : Answer U :=
  let last := s.read a % 65536; let at' := s.read (a + 2)
  if !s.there a 10 then .unsaid
  else if !canonical at' then .fault 13 0
  else .goes { s with rights := if idt then { s.rights with idt := at', idtLast := last } else { s.rights with gdt := at', gdtLast := last } }
/-- **cr0.** Paging and protection can only be there together, and in 64-bit mode paging cannot be switched off; NW without CD is a fault; without WP there is no CET. Bits that have no meaning (and ET as 0) are not said -/
def setCr0 (x : Nat) (s : State U) : Answer U :=
  if 2 ^ 32 ≤ x then .fault 13 0
  else if !bit 31 x ∨ !bit 0 x ∨ (bit 29 x ∧ !bit 30 x) ∨ (!bit 16 x ∧ bit 23 s.rights.cr4) then .fault 13 0
  else if x &&& 0xE005003F ≠ x ∨ !bit 4 x then .unsaid
  else .goes { s with rights := { s.rights with cr0 := x } }
/-- **cr4.** In 64-bit mode PAE must stay on, and the number of levels of the page tables (LA57, bit 12) must stay as it is. Bits from 11 on are not on every processor: not said, but for four, and those for a processor that has them (`cpuid`); on any other one they are fault 13. UMIP, 11 (3A, 2.5): `sgdt`, `sidt`, `sldt`, `smsw`, `str` are faults in ring 3. OSXSAVE, 18: `xsave` and its like work. SMEP and SMAP, 20 and 21 (3A, 5.6): said for a processor that has them (CPUID, leaf 7, EBX, bits 7 and 20); on any other one this is fault 13. What they do is not in this file: they add faults where ring 0 runs, reads or writes a page that ring 3 may use, and our code never does that: `own_pages` in Ready.lean -/
def setCr4 (x : Nat) (s : State U) : Answer U :=
  if 2 ^ 32 ≤ x then .fault 13 0
  else if !bit 5 x ∨ bit 12 x ≠ bit 12 s.rights.cr4 then .fault 13 0
  else if bits 12 6 x ≠ 0 ∨ bit 19 x ∨ 2 ^ 22 ≤ x then .unsaid
  else .goes { s with rights := { s.rights with cr4 := x } }
/-- **cr3**: the place of the first page table; it must be one that this processor can name. The processor forgets what it has kept of the old tables, but not of global pages: so PGE (cr4, bit 7) must be off, and it has forgotten those when PGE was switched off (3A, 5.10.4.1). With PCIDE the low bits mean something else: not said -/
def setCr3 (x : Nat) (s : State U) : Answer U :=
  if 2 ^ s.rights.phys ≤ x then .fault 13 0
  else if x % 4096 ≠ 0 ∨ bit 7 s.rights.cr4 ∨ bit 17 s.rights.cr4 ∨ 52 < s.rights.phys then .unsaid
  else .goes { s with rights := { s.rights with cr3 := x } }
/-- **`wrmsr`**, for two registers. EFER: LME cannot change while paging is on; LMA is not ours to change; bits but SCE, LME, LMA and NXE are not on every processor: not said. SYSENTER_CS: 0 makes `sysenter` a fault -/
def writeMsr (n x : Nat) (s : State U) : Answer U :=
  if n = 0xC0000080 then
    if bit 8 x ≠ bit 8 s.rights.efer ∧ bit 31 s.rights.cr0 then .fault 13 0
    else if x &&& 0xD01 ≠ x ∨ bit 10 x ≠ bit 10 s.rights.efer then .unsaid
    else .goes { s with rights := { s.rights with efer := x } }
  else if n = 0x174 then .goes { s with rights := { s.rights with sysenter := x } }
  else .unsaid
/-- **`ltr`** (volume 2A; 3A, 10.2.3): the line `sel` and the one after it, 16 bytes, must be a free task state of 64 bits (kind 9); the processor marks it as busy (bit 41). A size in pages (G) is not said -/
def loadTask (x : Nat) (s : State U) : Answer U :=
  let sel := x % 65536; let a := s.rights.gdt + sel / 8 * 8; let d := s.read a; let e := s.read (a + 8)
  if sel / 4 = 0 then .fault 13 0
  else if bit 2 sel then .fault 13 (about sel)
  else if s.rights.gdtLast < sel / 8 * 8 + 15 then (if sel / 8 * 8 + 7 ≤ s.rights.gdtLast ∧ !present d then .unsaid else .fault 13 (about sel))      -- cut off by the end, and not present: Intel 13, AMD 11
  else if !s.there a 16 then .unsaid
  else if bits 40 5 d ≠ 9 then .fault 13 (about sel)
  else if !present d then (if bits 40 5 e ≠ 0 then .unsaid else .fault 11 (about sel))
  else if bits 40 5 e ≠ 0 then .fault 13 (about sel)
  else if bit 55 d ∨ !canonical (baseOf d + bits 0 32 e * 2 ^ 32) ∨ !s.writable a 8 then .unsaid
  else .goes { s.write a (bytes (d + 2 ^ 41)) with rights := { s.rights with tss := baseOf d + bits 0 32 e * 2 ^ 32, tssLast := bits 0 16 d + bits 48 4 d * 2 ^ 16 } }
/-- `lldt`: only "there is none" -/
def loadLocal (x : Nat) (s : State U) : Answer U := if x % 65536 / 4 = 0 then .goes { s with rights := { s.rights with ldt := 0 } } else .unsaid
/-- `mov` to dr7 (3B, 20.2.4): bit 10 is always 1; with GD (bit 13) switched on the instruction itself is a trap -/
def setDr7 (x : Nat) (s : State U) : Answer U :=
  if 2 ^ 32 ≤ x then .fault 13 0
  else if bit 13 s.rights.dr7 ∨ x &&& 0xDC00 ≠ 0x400 then .unsaid
  else .goes { s with rights := { s.rights with dr7 := x } }
/-! ## The way up: a trap (3A, 7.12, 7.14) -/
/-- why: `int n` of the program, or a fault, or an interrupt from outside -/
inductive Cause where
  | asked | other
deriving DecidableEq
/-- a gate: 16 bytes of the table (3A, 7.14.1) -/
structure Gate where
  (place cs ist kind ring : Nat) (present : Bool)
deriving DecidableEq
def gate (s : State U) (n : Nat) : Gate :=
  let a := s.read (s.rights.idt + 16 * n); let b := s.read (s.rights.idt + 16 * n + 8)
  ⟨bits 0 16 a + bits 48 16 a * 2 ^ 16 + bits 0 32 b * 2 ^ 32, bits 16 16 a, bits 32 3 a, bits 40 5 a, bits 45 2 a, bit 47 a⟩
/-- **what the processor does at trap `n`**. RF (bit 16) in the flags of `s` is the one that it puts on the stack: for most faults it is 1 there, whatever it was in the program (3B, 20.3.1.1), so that the instruction is not stopped twice at a breakpoint; `rip`: where the program goes on (behind `int n`, or at the instruction that failed); `code`: the error code, for the faults that have one -/
def trap (s : State U) (why : Cause) (n rip : Nat) (code : Option Nat) : Answer U :=
  let g := gate s n; let c := line s g.cs; let new := ringOf c
  let ext := if why = .asked then 0 else 1                                        -- EXT, bit 0 of the codes below: the program has not asked for this trap (3A, 7.13)
  if s.rights.idtLast < 16 * n + 15 then .fault 13 (8 * n + 2 + ext)              -- 2: the code names a gate
  else if !s.there (s.rights.idt + 16 * n) 16 then .unsaid
  else if g.kind ≠ 14 ∧ g.kind ≠ 15 then .fault 13 (8 * n + 2 + ext)
  else if why = .asked ∧ g.ring < s.ring then .fault 13 (8 * n + 2)               -- only gates that are open to this ring
  else if !g.present then .fault 11 (8 * n + 2 + ext)
  else if g.cs / 4 = 0 then .fault 13 ext
  else if !named s g.cs then .fault 13 (about g.cs + ext)
  else if !s.there (s.rights.gdt + g.cs / 8 * 8) 8 then .unsaid
  else if !isCode c ∨ s.ring < new then .fault 13 (about g.cs + ext)
  else if !present c ∧ !long c then .unsaid
  else if !present c then .fault 11 (about g.cs + ext)
  else if !long c then .fault 13 (about g.cs + ext)
  else if !canonical g.place ∨ conforming c ∨ !marked c ∨ g.kind = 15 ∨ new ≠ 0 then .unsaid           -- ours: interrupt gates to a code segment of ring 0
  else
    -- the stack: by number from the task state, or its line for ring 0, or, if the ring stays, the one that is there (3A, 7.14.2, 7.14.5, 10.7)
    let k := if g.ist = 0 then 4 else 28 + 8 * g.ist
    let changed := g.ist ≠ 0 ∨ s.ring ≠ 0
    if changed ∧ (s.rights.tssLast < k + 7 ∨ !s.there (s.rights.tss + k) 8) then .unsaid
    else
      let sp := if changed then s.read (s.rights.tss + k) else s.at'.rsp; let top := sp / 16 * 16
      let l := [s.at'.ss, s.at'.rsp, s.at'.flags, s.at'.cs, rip] ++ code.toList
      if !canonical sp ∨ top < 48 ∨ !s.writable (top - 48) 48 then .unsaid
      else
        let t := s.write (top - 8 * l.length) (l.reverse.flatMap bytes)      -- each number lies 8 bytes below the one before it
        .goes { t with at' := ⟨g.place, g.cs / 4 * 4, entered s.at'.flags, top - 8 * l.length, if s.ring = 0 then s.at'.ss else 0⟩ }
/-! ## An instruction of ring 3 -/
/-- ring 3 may do this at the address `a`: read, write, run -/
inductive Way where
  | read | write | run
def may (m : Mem) (cr3 : Nat) (w : Way) (a : Nat) : Prop := ∃ p, (translate m cr3 a = some p) ∧ (p.user = true) ∧ (match w with | .read => True | .write => p.write = true | .run => p.exec = true)
/-- the flags that ring 3 cannot change: IF and IOPL; and VM, VIF, VIP -/
def held (f : Nat) : Nat := f &&& 0x1A3200
/-- the table offers ring 3 one code segment and one for the stack, `c` and `d`: every other line is none, or faults when ring 3 loads it as such (3A, 6.8). It must be so: a program may change to any that is offered; seen in QEMU -/
def Offers (s : State U) (c d : Nat) : Prop := ∀ (sel : Nat), named s sel = true → present (line s sel) = true → (isCode (line s sel) = true → (ringOf (line s sel) = 3 ∨ conforming (line s sel) = true) → sel / 8 = c / 8) ∧ (isData (line s sel) = true → ringOf (line s sel) = 3 → sel / 8 = d / 8)
/-- two machines that ring 3 cannot tell apart: the same registers, segments and page tables, and the same bytes where it may read -/
def Alike (s t : State U) : Prop := (t.at' = s.at') ∧ (t.others = s.others) ∧ (t.rights = s.rights) ∧ (∀ (a : Nat), translate t.mem t.rights.cr3 a = translate s.mem s.rights.cr3 a) ∧
  (∀ (a : Nat) (p : Page), translate s.mem s.rights.cr3 a = some p → p.user = true → t.mem p.place = s.mem p.place) ∧ (t.segs = s.segs)
/-- **all that is assumed of an instruction in ring 3**, whatever it is: it stays there, with our two segments if there are no others; IF and IOPL stay; the registers of `Rights` stay; a byte of real memory changes only where the page tables let ring 3 write (true of a processor only if it has no marks to write into the tables: `quiet`); and what comes out, in registers and in bytes, depends on nothing but the program's registers, the bytes that the page tables let it read, and `x`, what comes from outside (the kind of the processor, random numbers).
Instructions that would do more are faults in ring 3 (3A, 6.9), or lead through the tables (far jumps, 6.8), or are switched off (`syscall`, `sysenter`): see README.md for the switches -/
structure Own {X : Type _} (P : X → State U → State U) : Prop where
  ring : ∀ (x : X) (s : State U), s.ring = 3 → (P x s).ring = 3
  segments : ∀ (x : X) (s : State U), s.ring = 3 → Offers s s.at'.cs s.at'.ss → ((P x s).at'.cs = s.at'.cs) ∧ ((P x s).at'.ss = s.at'.ss)
  flags : ∀ (x : X) (s : State U), s.ring = 3 → held (P x s).at'.flags = held s.at'.flags
  rights : ∀ (x : X) (s : State U), s.ring = 3 → (P x s).rights = s.rights
  writes : ∀ (x : X) (s : State U), s.ring = 3 → ∀ (q : Nat), (¬ ∃ a, (may s.mem s.rights.cr3 .write a) ∧ (∃ p, (translate s.mem s.rights.cr3 a = some p) ∧ (p.place = q))) → (P x s).mem q = s.mem q
  reads : ∀ (x : X) (s t : State U), s.ring = 3 → Alike s t →
    ((P x t).at' = (P x s).at') ∧ ((P x t).others = (P x s).others) ∧ (∀ (a : Nat) (p : Page), translate s.mem s.rights.cr3 a = some p → p.user = true → (P x t).mem p.place = (P x s).mem p.place) ∧ ((P x t).segs = (P x s).segs)
/-- one step of the machine in ring 3: an instruction of the program, or a trap with any number, if the gates let it in; a trap whose delivery fails is general protection, and so on -/
inductive Step {X : Type _} (P : X → State U → State U) : State U → State U → Prop
  | own {s : State U} (x : X) : s.ring = 3 → Step P s (P x s)
  | asked {s t : State U} (n : Nat) : s.ring = 3 → n < 256 → trap s .asked n (s.at'.rip + 2) none = .goes t → Step P s t
  | other {s t : State U} (n : Nat) (code : Option Nat) : s.ring = 3 → n < 256 → trap s .other n s.at'.rip code = .goes t → Step P s t
end Level
