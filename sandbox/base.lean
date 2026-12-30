/-! ## The base of the sandbox (GPL-2.0-only). build.sh puts the first part of start/base.lean, the assembler, in front of this text.
It is started by start/entry.S like the base of the trusted screen, and decides nothing: it does what the records of `sys` say, one after the other. Interrupts are off except while the firmware or a process runs. -/
/-! ### Where things lie: the window of 512 MiB from 0x80000000 on -/
def TABLE : Nat := 0x80004000      -- the places of the programs
def BLOCKS : Nat := 0x80004100     -- the firmware's name for disks, and `STOP` for the screen
def WORD : Nat := 0x80004120
def RING : Nat := 0x80008000       -- ring.S; from 0x3F00 on what ends a program of nano
def RINGLEN : Nat := 0x5400
def PROGRAMS : Nat := 0x80010000
def REC : Nat := 0x80800000        -- the records, 2 MiB
def BUF : Nat := 0x80A00000        -- one block
def V : Nat := 0x80B00000          -- our own numbers, 8 bytes each, see below; from V + 0x1000 on copies of what the firmware has in its memory
def HANDLES : Nat := V + 0x10000
def DEV : Nat := V + 0x20000       -- for each disk 64 bytes: `this`, its number, its functions `read`, `write` and `flush`
def WORK : Nat := 0x81000000
def TOP : Nat := 0x8E000000
def W : Nat := 0x8E000000          -- the memory of sys.lean: 32 MiB, and behind it four processes of 64 MiB
def OWN : Nat := 0x2000000
def SIZE : Nat := 0x12000000
/-- V + ..: 0 the next record, 8 the program that runs, 216 the end of the records; from the registers of the entry: 16 what to add to a place here for its real address, 24 the boot services, 32 the gate, 40 the system table, 48 the firmware's CopyMem;
    56 its function for keys, 64 its event for them, 72 `this` for it, 80 its function for text, 88 `this` for it, 120 its function for colours, 96, 104 what they give, 112 BOSS, 136 how many disks, 144 .. 176 for the start, 184 .. 208 for one record -/
def vars : List Ins := [.num 11 V]
def loop := 0
def copy := 1
def poke := 2
def run := 3
def back := 4
def load := 5
def key := 6
def stop := 7
def move := 8
def store := 9
def print := 10
def enter := 11
def forward := 12
def zero := 13
def poll := 14
def boss := 15
def flush := 17
def look := 16      -- a key has been read, or not
/-- call the gate; `l`: a new label -/
def gate (l : Nat) : List Ins := [.adr 15 l, .ld 14 11 32, .jr 14, .lab l] ++ vars
/-- register `d` gets the real address of `a` -/
def real (d a : Nat) : List Ins := [.num d a, .ld 0 11 16, .add d 0]
/-- `n` bytes from the real address in rdx to `a` -/
def peek (l a n : Nat) : List Ins := real 1 a ++ [.num 8 n, .ld 0 11 48] ++ gate l
/-- go on only if the firmware said 0 -/
def good : List Ins := [.cmpi 0 0, .jcc unequal stop]
def low (d : Reg) : List Ins := [.shl d 32, .shr d 32]
/-- BOSS + 16, `begin` of ring.S; rax: the clock, not 0 -/
def clock (l : Nat) : List Ins := [.ld 14 11 112, .lea 14 14 16, .adr 15 l, .jr 14, .lab l] ++ vars ++ [.cmpi 0 0, .jcc equal stop]
/-- the start: registers as in start/base.lean -/
def start : List Ins := List.flatten [
  vars, [.st 11 16 12, .st 11 24 6, .st 11 32 14, .st 11 40 13, .st 11 48 7, .num 3 W, .num 2 (W + OWN), .num 0 0, .lab 90, .st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 90],
  [.ld 2 11 24], peek 100 (V + 0x1000) 384,
  [.num 1 0, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 256)], gate 101,      -- no watchdog
  [.ld 2 11 40], peek 102 (V + 0x2000) 104, [.ld 0 11 0x2040, .st 11 88 0, .ld 2 11 0x2030, .st 11 72 2], peek 103 (V + 0x2100) 24, [.ld 0 11 0x2108, .st 11 56 0, .ld 0 11 0x2110, .st 11 64 0],
  [.ld 2 11 88], peek 104 (V + 0x2100) 56, [.ld 0 11 0x2108, .st 11 80 0, .ld 0 11 0x2128, .st 11 120 0, .ld 1 11 88, .ld 0 11 0x2130], gate 119,      -- an empty screen
  -- BOSS: 4 MiB below 2 GiB (kind 1, code), in it a multiple of 2 MiB; zero, since each process has it in its tables; ring.S comes to its beginning
  [.num 0 0x7FFFFFFF, .st 11 144 0], real 9 (V + 144), [.num 1 1, .num 2 1, .num 8 1024, .ld 0 11 (0x1000 + 40)], gate 120, good, [.ld 1 11 144, .num 0 0x1FFFFF, .add 1 0, .shr 1 21, .shl 1 21, .st 11 112 1],
  [.num 2 0x200000, .num 8 0, .ld 0 11 (0x1000 + 360)], gate 126, [.ld 1 11 112],
  real 2 RING, [.num 8 RINGLEN, .ld 0 11 48], gate 121, [.ld 0 11 112, .lea 0 0 8], gate 127,      -- and `note` of ring.S sees the firmware's page tables
  -- how many ticks of the clock are 50 ms
  clock 122, [.st 11 152 0, .num 1 50000, .ld 0 11 (0x1000 + 248)], gate 123, good, clock 124, [.ld 1 11 152, .sub 0 1, .num 3 (W + 0x1300000), .st 3 8 0, .ld 0 11 112, .st 3 16 0, .ld 0 11 16, .st 3 24 0],
  -- what ends a program of nano
  [.num 12 (RING + 0x3F00), .num 13 (W + 0x1370000), .num 14 64, .adr 10 125, .jmp move, .lab 125], vars,
  -- the disks: LocateHandleBuffer, then for each HandleProtocol
  real 2 BLOCKS, real 9 (V + 136), real 10 (V + 144), [.num 1 2, .num 8 0, .ld 0 11 (0x1000 + 312)], gate 105, good,
  [.ld 8 11 136, .num 3 (W + 0x1300000), .st 3 0 8, .cmpi 8 1001, .jcc atLeast stop, .shl 8 3, .ld 2 11 144], real 1 HANDLES, [.ld 0 11 48], gate 106, [.num 0 0, .st 11 152 0, .lab 107, .ld 1 11 152, .ld 0 11 136, .cmp 1 0, .jcc atLeast 110],
  [.shl 1 3, .num 3 HANDLES, .add 3 1, .ld 1 3 0], real 2 BLOCKS, real 8 (V + 160), [.ld 0 11 (0x1000 + 152)], gate 108, good,
  [.ld 2 11 160], peek 109 (V + 0x2200) 48, [.ld 2 11 0x2208], peek 111 (V + 0x2300) 32,
  [.ld 1 11 152, .shl 1 6, .num 3 DEV, .add 3 1, .ld 0 11 160, .st 3 0 0, .ld 0 11 0x2300], low 0, [.st 3 8 0, .ld 0 11 0x2218, .st 3 16 0, .ld 0 11 0x2220, .st 3 24 0, .ld 0 11 0x2228, .st 3 32 0],
  [.ld 1 11 152, .shl 1 5, .num 3 (W + 0x1300020), .add 3 1, .ld 0 11 0x2300, .st 3 0 0, .ld 0 11 0x2308, .st 3 8 0, .ld 0 11 0x2318, .st 3 16 0],      -- a disk for sys: 24 bytes of what the firmware says about it
  [.ld 1 11 152, .lea 1 1 1, .st 11 152 1, .jmp 107, .lab 110],
  -- the first record: `sys`, on 512 bytes
  [.num 3 REC, .st 11 0 3, .num 0 (512 * 4294967296), .st 3 0 0, .num 0 (3 * 4294967296), .st 3 8 0, .lea 3 3 16, .st 11 216 3, .jmp loop]]
/-- a and the length c, both below 2^32, lie in W? -/
def inside (a c : Reg) : List Ins := [.mov 0 a, .add 0 c, .cmpi 0 (SIZE + 1), .jcc atLeast stop]
/-- disk r8, block rcx + 2^32 * rdx: the first arguments of its functions; rbx: its place in DEV -/
def device : List Ins := [.ld 0 11 136, .cmp 8 0, .jcc atLeast stop, .shl 8 6, .num 3 DEV, .add 3 8, .mov 8 2, .shl 8 32, .or 8 1, .ld 1 3 0, .ld 2 3 8, .num 9 512] ++ real 10 BUF
def kinds : List (Nat × Nat) := [(1, copy), (2, poke), (3, run), (4, load), (5, key), (6, store), (8, print), (9, enter), (10, forward), (11, zero), (12, poll), (13, boss), (14, flush)]
def base : List Ins := List.flatten [
  -- the next record: r8 a, rcx b, rdx c, r9 k, rbx behind it
  [.lab loop], vars, [.ld 3 11 0, .lea 9 3 16, .ld 0 11 216, .cmp 0 9, .jcc below stop, .ld 8 3 0, .mov 1 8], low 8, [.shr 1 32, .ld 2 3 8, .mov 9 2], low 2, [.shr 9 32, .lea 3 3 16, .st 11 0 3],
  kinds.flatMap (fun (k, l) => [.cmpi 9 k, .jcc equal l]), [.jmp stop],
  -- 1: copy c bytes from a to b; the two pieces must not overlap
  [.lab copy], inside 8 2, inside 1 2, [.mov 0 8, .add 0 2, .cmp 0 1, .jcc below 202, .jcc equal 202, .mov 0 1, .add 0 2, .cmp 8 0, .jcc below stop, .lab 202],
  [.num 0 W, .mov 12 8, .add 12 0, .mov 13 1, .add 13 0, .mov 14 2, .adr 10 loop, .jmp move],
  -- 2: write the 8 bytes b c to a
  [.lab poke, .cmpi 8 (SIZE - 8 + 1), .jcc atLeast stop, .ld 0 3 (4294967296 - 12), .num 1 W, .add 1 8, .st 1 0 0, .jmp loop],
  -- 3: run program a on b bytes at 0
  [.lab run, .cmpi 8 6, .jcc atLeast stop, .cmpi 1 (0x100000 + 1), .jcc atLeast stop, .st 11 8 8, .num 9 TABLE, .mov 0 8, .shl 0 3, .add 9 0, .ld 9 9 0, .num 7 W, .mov 6 1, .num 2 WORK, .num 4 TOP, .mov 0 8, .num 8 (W + 0x200000), .cmpi 0 0, .jcc unequal 203, .num 8 REC, .lab 203, .adr 15 back, .num 0 TOP, .jr 9, .even, .lab back],
  vars, [.ld 8 11 8, .num 3 (W + 0x1200000), .cmpi 8 0, .jcc equal 204, .cmpi 7 0, .jcc unequal stop, .st 3 8 6, .jmp loop],      -- each program must end well
  [.lab 204, .cmpi 7 0, .jcc unequal stop, .cmpi 6 0, .jcc equal stop, .num 3 REC, .st 11 0 3, .add 3 6, .st 11 216 3, .jmp loop],      -- `sys`: its output are the next records
  -- 4 and 6: block b + 2^32 * c of disk a to 0x1320000, or from there. An error of a disk stops the machine
  [.lab load], device, [.ld 0 3 16], gate 207, good, [.num 12 BUF, .num 13 (W + 0x1320000), .num 14 512, .adr 10 loop, .jmp move],
  [.lab store, .st 11 184 8, .st 11 192 1, .st 11 200 2, .num 12 (W + 0x1320000), .num 13 BUF, .num 14 512, .adr 10 208, .jmp move, .lab 208], vars, [.ld 8 11 184, .ld 1 11 192, .ld 2 11 200], device, [.ld 0 3 24], gate 209, good, [.jmp loop],
  -- 14: disk a: all that was written is to be on it
  [.lab flush], device, [.ld 0 3 32], gate 217, good, [.jmp loop],
  -- 5: wait for a key; 12: look for one. 0 if there is none
  [.lab key], real 2 (V + 64), real 8 (V + 96), [.num 1 1, .ld 0 11 (0x1000 + 96)], gate 210, [.lab poll], real 2 (V + 104), [.ld 1 11 72, .ld 0 11 56], gate 211,
  [.ld 1 11 104, .shl 1 32, .shr 1 48, .cmpi 0 0, .jcc equal look, .num 1 0, .lab look, .num 3 (W + 0x1200010), .st 3 0 1, .jmp loop],
  -- 8: print the text at a, letters of 2 bytes with a 0 at the end, in colour b. An error of the output is ignored: no program may stop the machine by printing
  [.lab print, .cmpi 8 OWN, .jcc atLeast stop, .st 11 184 8, .mov 2 1, .ld 1 11 88, .ld 0 11 120], gate 212, [.ld 2 11 184, .num 0 W, .add 2 0, .ld 0 11 16, .add 2 0, .ld 1 11 88, .ld 0 11 80], gate 213, [.jmp loop],
  -- 9: into ring 3: context at a, page tables at b
  [.lab enter, .num 0 OWN, .cmp 8 0, .jcc atLeast stop, .cmp 1 0, .jcc atLeast stop, .num 0 W, .add 8 0, .mov 2 1, .add 2 0, .ld 0 11 16, .add 2 0, .mov 1 8, .ld 14 11 112, .adr 15 loop, .jr 14],
  -- 10: an interrupt for the firmware, number a
  [.lab forward, .cmpi 8 256, .jcc atLeast stop, .shl 8 2, .ld 0 11 112, .add 0 8, .lea 0 0 0x5000], gate 214, [.jmp loop],
  -- 11: c bytes from a on become 0
  [.lab zero], inside 8 2, [.num 0 W, .add 8 0, .mov 3 8, .add 3 2, .num 0 0, .lab 215, .cmp 8 3, .jcc atLeast loop, .st 8 0 0, .lea 8 8 8, .jmp 215],
  -- 13: c bytes from a to BOSS + b
  [.lab boss], inside 8 2, [.cmpi 1 0x20000, .jcc atLeast stop, .num 0 W, .add 8 0, .ld 0 11 16, .add 8 0, .mov 0 8, .mov 8 2, .mov 2 0, .ld 0 11 112, .add 1 0, .ld 0 11 48], gate 216, [.jmp loop],
  -- r14 bytes from r12 to r13, then to r10: eight at a time, the rest one by one
  [.lab move, .cmpi 14 8, .jcc below 220, .ld 0 12 0, .st 13 0 0, .lea 12 12 8, .lea 13 13 8, .num 0 8, .sub 14 0, .jmp move],
  [.lab 220, .cmpi 14 0, .jcc equal 221, .ldb 0 12 0, .stb 13 0 0, .lea 12 12 1, .lea 13 13 1, .num 0 1, .sub 14 0, .jmp 220, .lab 221, .jr 10],
  -- something is not as it must be: a word on the screen, and no more
  [.lab stop], vars, real 2 WORD, [.ld 1 11 88, .ld 0 11 80], gate 222, [.lab 223, .jmp 223]]
/-- the programs, in the order of sys.lean's numbers -/
def names : List String := ["sys", "show", "words", "fat", "boxtables", "boxgates"]
def pad (n : Nat) (l : List UInt8) : List UInt8 := l ++ List.replicate (n - l.length) 0
def up16 (n : Nat) : Nat := (n + 15) / 16 * 16
def spots (a : Nat) : List (List UInt8) → List Nat | [] => [] | p :: ps => a :: spots (a + up16 p.length) ps
/-- UEFI 2.10, 13.9: the name of the protocol for disks; and "STOP" -/
def phrases : List UInt8 := pad 32 [0x21, 0x5b, 0x4e, 0x96, 0x59, 0x64, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b] ++ [83, 0, 84, 0, 79, 0, 80, 0, 0, 0]
def image (ring : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  pad (TABLE - START) (assemble (start ++ base)) ++ (pad (BLOCKS - TABLE) ((spots PROGRAMS ps).flatMap le8) ++ (pad (RING - BLOCKS) phrases ++ (pad (PROGRAMS - RING) ring ++ ps.flatMap fun p => pad (up16 p.length) p)))
end Code
/-- CODEDIR RING > IMAGE -/
def main (a : List String) : IO Unit := do
  let [dir, ring] := a | throw (.userError "CODEDIR RING")
  let bytes := fun (f : String) => do return (← IO.FS.readBinFile f).toList
  let ring ← bytes ring; let ps ← Code.names.mapM fun n => bytes s!"{dir}/{n}.x86"; let a := Code.image ring ps
  let labs := (Code.start ++ Code.base).filterMap fun i => match i with | .lab n => some n | _ => none
  assert! labs.eraseDups.length == labs.length      -- no label twice
  assert! ((Code.start ++ Code.base).all fun i => match i with | .jmp l | .jcc _ l | .adr _ l => labs.contains l | _ => true)
  assert! ps.length == 6 && ring.length == Code.RINGLEN && a.length ≤ Code.REC - Code.START && (Code.assemble (Code.start ++ Code.base)).length ≤ Code.TABLE - Code.START
  (← IO.getStdout).write ⟨a.toArray⟩
