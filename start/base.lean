-- SPDX-License-Identifier: GPL-2.0-only
/-! # The base as machine code: what `obey` in proofs/Base.lean says, record by record, and the start before it
Only instructions that nano's decoder for Kraken knows (Testing/x86/Spec/X86/Kraken.lean), each in one form of fixed length. It runs in the window that nano's theorem wants, 2 to 3 GiB, from 0x80000000 on, with interrupts off.
Outside of it lies one routine, the gate (entry.S): it calls a function of the firmware, `rax`, with the arguments rcx, rdx, r8, r9, r10, and comes back to r15 with the result in rax; all other registers are lost.
`lean --run start/base.lean CODEDIR FONT > IMAGE` writes the bytes: these, and all else that lies in the window at the start. The .efi file holds them as they are. -/
namespace Code
abbrev Reg := Nat      -- 0 rax, 1 rcx, 2 rdx, 3 rbx, 4 rsp, 5 rbp, 6 rsi, 7 rdi, 8 .. 15
inductive Ins where
  | add (d s : Reg) | or (d s : Reg) | and (d s : Reg) | sub (d s : Reg) | cmp (d s : Reg) | mov (d s : Reg)
  | mul (d s : Reg) | shl (d : Reg) (n : Nat) | shr (d : Reg) (n : Nat) | cmpi (d : Reg) (n : Nat)
  | num (d : Reg) (n : Nat)      -- any number of 64 bits
  | ld (d b : Reg) (o : Nat) | st (b : Reg) (o : Nat) (s : Reg) | ldb (d b : Reg) (o : Nat) | stb (b : Reg) (o : Nat) (s : Reg) | lea (d b : Reg) (o : Nat)
  | jcc (c : Nat) (l : Nat) | jmp (l : Nat) | jr (r : Reg) | adr (d : Reg) (l : Nat)      -- `adr`: the place of a label
  | lab (l : Nat) | even      -- `even`: zeros up to a multiple of 4; nothing runs into them
  deriving DecidableEq
/-- conditions after `cmp a b`, without signs -/
def below := 2
def atLeast := 3
def equal := 4
def unequal := 5
def le4 (n : Nat) : List UInt8 := [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]
def le8 (n : Nat) : List UInt8 := le4 n ++ le4 (n / 4294967296)
def rex (w r b : Nat) : UInt8 := (0x40 + 8 * w + 4 * (r / 8) + b / 8).toUInt8
def two (op : UInt8) (d s : Reg) : List UInt8 := [rex 1 s d, op, (0xC0 + 8 * (s % 8) + d % 8).toUInt8]
/-- the bytes behind the operation: register `r`, memory at `b + o` -/
def at' (r b o : Nat) : List UInt8 := [(0x84 + 8 * (r % 8)).toUInt8, (0x20 + b % 8).toUInt8] ++ le4 o
/-- `p`: the place of this instruction; `f`: where the labels are -/
def Ins.bytes (f : Nat → Nat) (p : Nat) : Ins → List UInt8
  | .add d s => two 0x01 d s | .or d s => two 0x09 d s | .and d s => two 0x21 d s | .sub d s => two 0x29 d s | .cmp d s => two 0x39 d s | .mov d s => two 0x89 d s
  | .mul d s => [rex 1 d s, 0x0F, 0xAF, (0xC0 + 8 * (d % 8) + s % 8).toUInt8]
  | .shl d n => [rex 1 0 d, 0xC1, (0xE0 + d % 8).toUInt8, n.toUInt8] | .shr d n => [rex 1 0 d, 0xC1, (0xE8 + d % 8).toUInt8, n.toUInt8]
  | .cmpi d n => [rex 1 0 d, 0x81, (0xF8 + d % 8).toUInt8] ++ le4 n
  | .num d n => [rex 1 0 d, (0xB8 + d % 8).toUInt8] ++ le8 n
  | .ld d b o => [rex 1 d b, 0x8B] ++ at' d b o | .st b o s => [rex 1 s b, 0x89] ++ at' s b o
  | .ldb d b o => [rex 1 d b, 0x0F, 0xB6] ++ at' d b o | .stb b o s => [rex 0 s b, 0x88] ++ at' s b o
  | .lea d b o => [rex 1 d b, 0x8D] ++ at' d b o
  | .jcc c l => [0x0F, (0x80 + c).toUInt8] ++ le4 (4294967296 + f l - (p + 6)) | .jmp l => 0xE9 :: le4 (4294967296 + f l - (p + 5))
  | .jr r => [rex 0 0 r, 0xFF, (0xE0 + r % 8).toUInt8] | .adr d l => [rex 1 0 d, (0xB8 + d % 8).toUInt8] ++ le8 (f l)
  | .lab _ => [] | .even => List.replicate ((4 - p % 4) % 4) 0
/-- where each instruction begins -/
def places (p : Nat) : List Ins → List (Nat × Ins)
  | [] => []
  | i :: l => (p, i) :: places (p + (i.bytes (fun _ => 0) p).length) l
def START : Nat := 0x80000000
def labels (l : List (Nat × Ins)) : List (Nat × Nat) := l.filterMap fun (p, i) => match i with | .lab n => some (n, p) | _ => none
def assemble (l : List Ins) : List UInt8 := let ps := places START l; let ls := labels ps; ps.flatMap fun (p, i) => i.bytes (fun n => (ls.lookup n).getD 0) p

/-! ## Where things lie -/
def TABLE : Nat := 0x80002000      -- made by the build: the places of the programs, 8 bytes each, and at the end the length of the font
def BLOCKS : Nat := 0x80002800     -- two names of protocols of the firmware, 16 bytes each, and `STOP` for the screen
def GRAPHICS : Nat := 0x80002810
def WORD : Nat := 0x80002820
def FONTS : Nat := 0x80003000
def W : Nat := 0x81000000          -- the memory of drive.lean, 32 MiB
def SIZE : Nat := 0x2000000
def REC : Nat := 0x83000000        -- the records, 2 MiB
def BUF : Nat := 0x83200000        -- a piece of a disk
def V : Nat := 0x83300000          -- our own numbers, 8 bytes each, see below; from V + 0x1000 on copies of what the firmware has in its memory
def HANDLES : Nat := V + 0x10000
def DEV : Nat := V + 0x20000       -- for each device 32 bytes: `this`, the number of its disk, its function `read`
def WORK : Nat := 0x88000000
def TOP : Nat := 0xA0000000
/-- V + ..: 0 the next record, 8 the program that runs; from the registers of the entry: 16 what to add to a place here for its real address, 24 the boot services, 32 the gate, 40 the system table, 48 the firmware's CopyMem;
    56 its function for keys, 64 its event for them, 72 `this` for it, 80 its function for text, 88 `this` for it, 96, 104 what they give, 112 the screen, 120 bytes from line to line, 128 lines, 136 how many devices, 144 .. 176 for the start, 184 .. 208 for drawing, 216 the end of the records -/
def vars : List Ins := [.num 11 V]
/-! labels -/
def loop := 0
def copy := 1
def poke := 2
def run := 3
def back := 4
def load := 5
def key := 6
def stop := 7
def move := 8
def fresh := 100      -- the first one for the pieces below

/-- call the gate; `l`: a new label -/
def gate (l : Nat) : List Ins := [.adr 15 l, .ld 14 11 32, .jr 14, .lab l] ++ vars
/-- register `d` gets the real address of `a` -/
def real (d a : Nat) : List Ins := [.num d a, .ld 0 11 16, .add d 0]
/-- `n` bytes from the real address in rdx to `a` -/
def peek (l a n : Nat) : List Ins := real 1 a ++ [.num 8 n, .ld 0 11 48] ++ gate l
/-- go on only if the firmware said 0 -/
def good : List Ins := [.cmpi 0 0, .jcc unequal stop]
/-- the low 4 bytes only -/
def low (d : Reg) : List Ins := [.shl d 32, .shr d 32]
/-- entry.S gives five numbers in registers: r12 what to add for a real address, rsi the boot services, r14 the gate, r13 the system table, rdi the firmware's CopyMem. Nothing is known of the memory; W is made zero here -/
def start : List Ins := List.flatten [
  vars, [.st 11 16 12, .st 11 24 6, .st 11 32 14, .st 11 40 13, .st 11 48 7, .num 3 W, .num 2 (W + SIZE), .num 0 0, .lab 90, .st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 90, .lab 91],
  vars, [.ld 2 11 24], peek 100 (V + 0x1000) 384,
  [.num 1 0, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 256)], gate 101,      -- no watchdog
  [.ld 2 11 40], peek 102 (V + 0x2000) 104, [.ld 0 11 0x2040, .st 11 88 0, .ld 2 11 0x2030, .st 11 72 2], peek 103 (V + 0x2100) 24, [.ld 0 11 0x2108, .st 11 56 0, .ld 0 11 0x2110, .st 11 64 0],
  [.ld 2 11 88], peek 104 (V + 0x2100) 16, [.ld 0 11 0x2108, .st 11 80 0],
  -- the devices: LocateHandleBuffer, then for each HandleProtocol
  real 2 BLOCKS, real 9 (V + 136), real 10 (V + 144), [.num 1 2, .num 8 0, .ld 0 11 (0x1000 + 312)], gate 105, good,
  [.ld 8 11 136, .cmpi 8 4001, .jcc atLeast stop, .shl 8 3, .ld 2 11 144], real 1 HANDLES, [.ld 0 11 48], gate 106, [.num 0 0, .st 11 152 0, .lab 107, .ld 1 11 152, .ld 0 11 136, .cmp 1 0, .jcc atLeast 110],
  [.shl 1 3, .num 3 HANDLES, .add 3 1, .ld 1 3 0], real 2 BLOCKS, real 8 (V + 160), [.ld 0 11 (0x1000 + 152)], gate 108, good,
  [.ld 2 11 160], peek 109 (V + 0x2200) 32, [.ld 2 11 0x2208], peek 111 (V + 0x2300) 32,
  [.ld 1 11 152, .shl 1 5, .num 3 DEV, .add 3 1, .ld 0 11 160, .st 3 0 0, .ld 0 11 0x2300], low 0, [.st 3 8 0, .ld 0 11 0x2218, .st 3 16 0],
  [.ld 1 11 152, .shl 1 4, .num 3 (W + 0x1300020), .add 3 1, .ldb 0 11 0x2305, .ld 2 11 0x2308, .shr 2 32, .ld 8 11 0x2310], low 8, [.cmpi 8 4097, .jcc below 112, .num 2 0, .lab 112, .shl 2 32, .or 0 2, .st 3 0 0, .ld 0 11 0x2318, .st 3 8 0],
  [.ld 1 11 152, .lea 1 1 1, .st 11 152 1, .jmp 107, .lab 110],
  -- the screen
  real 1 GRAPHICS, real 8 (V + 168), [.num 2 0, .ld 0 11 (0x1000 + 320)], gate 113, good,
  [.ld 2 11 168], peek 114 (V + 0x2200) 32, [.ld 2 11 0x2218], peek 115 (V + 0x2300) 40, [.ld 2 11 0x2308], peek 116 (V + 0x2400) 40,
  [.num 3 (W + 0x1300000), .ld 0 11 0x2404, .st 3 0 0, .shr 0 32, .cmpi 0 65537, .jcc atLeast stop, .st 11 128 0, .ld 1 11 0x2420], low 1, [.ld 0 11 0x2408, .shr 0 32, .shl 0 32, .or 0 1, .st 3 8 0, .cmpi 1 16385, .jcc atLeast stop, .shl 1 2, .st 11 120 1],
  [.ld 0 11 0x2318, .st 11 112 0, .ld 0 11 0x2320, .num 1 0xFFFFFFFF, .cmp 0 1, .jcc below 117, .mov 0 1, .lab 117, .ld 1 11 136, .shl 1 32, .or 0 1, .st 3 16 0],
  -- the font, and the first record: `drive`, on 384 bytes
  [.num 12 FONTS, .num 13 (W + 0x1340000), .num 3 TABLE, .ld 14 3 (BLOCKS - 8 - TABLE), .adr 10 118, .jmp move, .lab 118], vars,
  [.num 3 REC, .st 11 0 3, .num 0 (15 + 384 * 4294967296), .st 3 0 0, .num 0 (3 * 4294967296), .st 3 8 0, .lea 3 3 16, .st 11 216 3, .jmp loop]]
/-- a and the length c, both below 2^32, lie in W? -/
def inside (a c : Reg) : List Ins := [.mov 0 a, .add 0 c, .cmpi 0 (SIZE + 1), .jcc atLeast stop]
/-- the programs, in the order of drive.lean's numbers -/
def names : List String := ["step", "cat", "echo", "grep", "head", "sort", "wc", "tail", "fat", "pixels", "dir", "path", "list", "once", "tree", "drive", "swap", "hex", "sha256sum", "strings", "cmp", "du", "help", "basename", "cal", "dirname", "expr", "false", "test", "true", "asa", "cksum", "cut", "dd", "expand", "fold", "iconv", "nl", "od", "unexpand", "uniq", "uuencode"]
def base : List Ins := List.flatten [
  -- the next record: rax a, rcx b, rdx c, r9 k
  [.lab loop], vars, [.ld 3 11 0, .lea 9 3 16, .ld 0 11 216, .cmp 0 9, .jcc below stop, .ld 8 3 0, .mov 1 8], low 8, [.shr 1 32, .ld 2 3 8, .mov 9 2], low 2, [.shr 9 32, .lea 3 3 16, .st 11 0 3],      -- r8 a, rcx b, rdx c, r9 k, rbx behind it
  [.cmpi 9 1, .jcc equal copy, .cmpi 9 2, .jcc equal poke, .cmpi 9 3, .jcc equal run, .cmpi 9 4, .jcc equal load, .cmpi 9 5, .jcc equal key],
  -- draw: c lines of k / 256 bytes from a on, to line b and the ones below, each with the firmware's CopyMem
  [.mov 0 9, .shl 0 56, .shr 0 56, .cmpi 0 6, .jcc unequal stop, .shr 9 8, .mov 10 9, .mul 10 2, .cmpi 10 (SIZE + 1), .jcc atLeast stop], inside 8 10,
  [.ld 0 11 120, .cmp 0 9, .jcc below stop, .mov 0 1, .add 0 2, .ld 10 11 128, .cmp 10 0, .jcc below stop, .ld 0 11 120, .mul 1 0, .ld 0 11 112, .add 1 0, .st 11 192 1, .num 0 W, .add 8 0, .ld 0 11 16, .add 8 0, .st 11 184 8, .st 11 200 9, .st 11 208 2],
  [.lab 200, .ld 0 11 208, .cmpi 0 0, .jcc equal loop, .ld 1 11 192, .ld 2 11 184, .ld 8 11 200, .ld 0 11 48], gate 201,
  [.ld 0 11 192, .ld 1 11 120, .add 0 1, .st 11 192 0, .ld 0 11 184, .ld 1 11 200, .add 0 1, .st 11 184 0, .ld 0 11 208, .num 1 1, .sub 0 1, .st 11 208 0, .jmp 200],
  -- copy c bytes from a to b; the two pieces must not overlap
  [.lab copy], inside 8 2, inside 1 2, [.mov 0 8, .add 0 2, .cmp 0 1, .jcc below 202, .jcc equal 202, .mov 0 1, .add 0 2, .cmp 8 0, .jcc below stop, .lab 202],
  [.num 0 W, .mov 12 8, .add 12 0, .mov 13 1, .add 13 0, .mov 14 2, .adr 10 loop, .jmp move],
  -- write the 8 bytes b c to a
  [.lab poke, .cmpi 8 (SIZE - 8 + 1), .jcc atLeast stop, .ld 0 3 (4294967296 - 12), .num 1 W, .add 1 8, .st 1 0 0, .jmp loop],
  -- run program a on b bytes
  [.lab run, .cmpi 8 names.length, .jcc atLeast stop, .cmpi 1 (0x100000 + 1), .jcc atLeast stop, .st 11 8 8, .num 9 TABLE, .mov 0 8, .shl 0 3, .add 9 0, .ld 9 9 0, .num 7 W, .mov 6 1, .num 2 WORK, .num 4 TOP, .mov 0 8, .num 8 (W + 0x200000), .cmpi 0 15, .jcc unequal 203, .num 8 REC, .lab 203, .adr 15 back, .jr 9, .even, .lab back],
  vars, [.ld 8 11 8, .num 3 (W + 0x1200000), .cmpi 8 15, .jcc equal 204, .cmpi 7 0, .jcc equal 205, .cmpi 7 (4294967296 - 1), .jcc equal 206, .cmpi 7 (4294967296 - 2), .jcc equal 206, .cmpi 7 1, .jcc unequal stop, .cmpi 6 0, .jcc unequal stop],
  [.lab 205, .num 0 0, .st 3 0 0, .st 3 8 6, .jmp loop,  .lab 206, .num 0 1, .st 3 0 0, .num 0 0, .st 3 8 0, .jmp loop],
  [.lab 204, .cmpi 7 0, .jcc unequal stop, .cmpi 6 0, .jcc equal stop, .num 3 REC, .st 11 0 3, .add 3 6, .st 11 216 3, .jmp loop],      -- `drive`: its output are the next records
  -- c bytes from sector b of device a
  [.lab load, .cmpi 2 65537, .jcc atLeast stop, .ld 0 11 136, .cmp 8 0, .jcc atLeast stop, .st 11 176 2, .mov 9 2, .mov 0 8, .shl 0 5, .num 3 DEV, .add 3 0, .mov 8 1, .ld 1 3 0, .ld 2 3 8], real 10 BUF, [.ld 0 3 16], gate 207,
  [.cmpi 0 0, .jcc equal 208, .num 3 (W + 0x1200010), .ld 0 3 0, .lea 0 0 1, .st 3 0 0, .jmp loop, .lab 208, .num 12 BUF, .num 13 (W + 0x1320000), .ld 14 11 176, .adr 10 loop, .jmp move],
  -- wait for a key; 0 if there is none in the end
  [.lab key], real 2 (V + 64), real 8 (V + 96), [.num 1 1, .ld 0 11 (0x1000 + 96)], gate 209, real 2 (V + 104), [.ld 1 11 72, .ld 0 11 56], gate 210,
  [.ld 1 11 104, .shl 1 32, .shr 1 48, .cmpi 0 0, .jcc equal 211, .num 1 0, .lab 211, .num 3 (W + 0x1200018), .st 3 0 1, .jmp loop],
  -- r14 bytes from r12 to r13, then to r10: eight at a time, the rest one by one
  [.lab move, .cmpi 14 8, .jcc below 212, .ld 0 12 0, .st 13 0 0, .lea 12 12 8, .lea 13 13 8, .num 0 8, .sub 14 0, .jmp move],
  [.lab 212, .cmpi 14 0, .jcc equal 213, .ldb 0 12 0, .stb 13 0 0, .lea 12 12 1, .lea 13 13 1, .num 0 1, .sub 14 0, .jmp 212, .lab 213, .jr 10],
  -- something is not as it must be: a word on the screen, and no more
  [.lab stop], vars, real 2 WORD, [.ld 1 11 88, .ld 0 11 80], gate 214, [.lab 215, .jmp 215]]
def pad (n : Nat) (l : List UInt8) : List UInt8 := l ++ List.replicate (n - l.length) 0
/-- the next multiple of 16 -/
def up16 (n : Nat) : Nat := (n + 15) / 16 * 16
def PROGRAMS : Nat := FONTS + 0x11000
/-- where the programs lie, the first one at `a` -/
def spots (a : Nat) : List (List UInt8) → List Nat | [] => [] | p :: ps => a :: spots (a + up16 p.length) ps
/-- UEFI 2.10, 13.9 and 12.9: the names of the protocols for disks and for the screen; and "STOP" -/
def phrases : List UInt8 := [0x21, 0x5b, 0x4e, 0x96, 0x59, 0x64, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b, 0xde, 0xa9, 0x42, 0x90, 0xdc, 0x23, 0x38, 0x4a, 0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a, 83, 0, 84, 0, 79, 0, 80, 0, 0, 0]
/-- all that lies in the window at the start, from its beginning on: the base, its table, the words, the font, the programs -/
def image (font : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  pad (TABLE - START) (assemble (start ++ base)) ++ ((pad (BLOCKS - 8 - TABLE) ((spots PROGRAMS ps).flatMap le8) ++ le8 font.length) ++ (pad (FONTS - BLOCKS) phrases ++ (pad 0x11000 font ++ ps.flatMap fun p => pad (up16 p.length) p)))

/-! ## Before the base: `prep`
It runs where the firmware has loaded it, at any address, with the firmware's tables: so no `adr` in it, only places counted from its own beginning, rbx. entry.S lies in front of it (`STUB`, `GATE`), the image behind it. -/
namespace Prep
/-- how much shorter than 2^32: a displacement below 0 -/
def minus (n : Nat) : Nat := 4294967296 - n
def STUB : Nat := 144      -- so far in front of `prep`: call rax, then jump to r15
def GATE : Nat := 128      -- and the gate, which is copied
/-- in the gate: the tables of the firmware, ours, the firmware's stack; and where it begins for the first time -/
def THEIRS : Nat := 80
def OURS : Nat := 88
def STACK : Nat := 96
def FIRST : Nat := 64
def PREP : Nat := 0x400      -- the room for `prep`, with the length of the image, a multiple of 8, and a word at the end
def LEN : Nat := 0x3D8
def SAY : Nat := 0x3E0
/-- pages of 4096 bytes: 512 MiB, up to 2 MiB in front of them, three tables and the gate -/
def PAGES : Nat := 131072 + 511 + 4
def ADDRESS : Nat := 0x000FFFFFFFFFF000      -- the bits of an entry that are an address
/-- bits 46 to 51 of an address. No table lies above 64 TiB; so one of them means encrypted memory (AMD SEV puts its mark at 47 or 51), and our own entries would lack the mark -/
def HIGH : Nat := 0x000FC00000000000
/-- 8 bytes at a time from r8 to r9, up to r10 -/
def eight (l : Nat) : List Ins := [.lab l, .ld 0 8 0, .st 9 0 0, .lea 8 8 8, .lea 9 9 8, .cmp 9 10, .jcc below l]
/-- the first piece, up to the call of AllocatePages(1: below the number, 1: LoaderCode, pages, number). From entry.S: rcx what cpuid says, rbp cr4, rdi cr3, r13 the system table, rbx the beginning of `prep`, rsp a stack with 88 bytes of room.
Wanted: XSAVE and AVX; not five levels of tables, no PCID, no CET (its shadow stacks know nothing of our jumps); no encrypted memory, see `HIGH`. `back`: where it goes on -/
def prep1 (back : Nat) : List Ins := [
  .num 0 0x14000000, .and 1 0, .cmp 1 0, .jcc unequal 9, .num 0 0x821000, .and 0 5, .cmpi 0 0, .jcc unequal 9, .num 0 HIGH, .and 0 7, .cmpi 0 0, .jcc unequal 9,
  .num 0 0x7FFFFFFF, .st 4 64 0, .num 1 1, .num 2 1, .num 8 PAGES, .lea 9 4 64, .ld 6 13 96, .ld 0 6 40, .lea 15 3 back, .lea 14 3 (minus STUB), .jr 14]
/-- the second piece. r12 the window's memory, r14 the tables behind it -/
def prep2 : List Ins := List.flatten [
  [.cmpi 0 0, .jcc unequal 9, .ld 12 4 64, .lea 12 12 0x1FFFFF, .shr 12 21, .shl 12 21, .num 14 0x20000000, .add 14 12],
  -- the firmware's first table, and its second one for the first 512 GiB
  [.num 11 ADDRESS, .mov 8 7, .and 8 11, .mov 9 14, .lea 10 14 0x1000], eight 2, [.ld 8 14 0, .mov 0 8, .shl 0 63, .cmpi 0 0, .jcc equal 9, .num 0 HIGH, .and 0 8, .cmpi 0 0, .jcc unequal 9, .and 8 11, .lea 10 14 0x2000], eight 3,
  -- in them the gigabyte from 0x80000000 on is ours: a table with 256 pages of 2 MiB, and nothing behind them
  [.lea 0 14 0x1003, .st 14 0 0, .lea 0 14 0x2003, .st 14 0x1010 0, .lea 0 12 0x83, .num 1 0x200000, .lea 10 14 0x2800, .lab 4, .st 9 0 0, .add 0 1, .lea 9 9 8, .cmp 9 10, .jcc below 4],
  [.num 0 0, .lea 10 14 0x3000, .lab 5, .st 9 0 0, .lea 9 9 8, .cmp 9 10, .jcc below 5],
  -- the gate and its numbers; the image
  [.lea 8 3 (minus GATE), .lea 10 14 (0x3000 + GATE)], eight 6, [.st 14 (0x3000 + THEIRS) 7, .st 14 (0x3000 + OURS) 14, .st 14 (0x3000 + STACK) 4, .lea 8 3 PREP, .mov 9 12, .ld 10 3 LEN, .add 10 12], eight 7,
  -- cr4 with OSXSAVE and without PGE: then no page of the firmware outlives a change of tables. For xsetbv 7, 0, 0; for the base five numbers and its first place
  [.num 0 0xFFFFFFFFFFFFFF7F, .and 5 0, .num 0 0x40000, .or 5 0, .lea 14 14 0x3000, .num 15 START, .sub 12 15, .ld 7 6 352, .num 0 7, .num 1 0, .num 2 0, .lea 8 14 FIRST, .jr 8]]
/-- `STOP: start` on the screen, and no more -/
def prep3 (halt : Nat) : List Ins := [.lab 9, .ld 1 13 64, .lea 2 3 SAY, .ld 0 1 8, .lea 15 3 halt, .lea 14 3 (minus STUB), .jr 14]
def size (l : List Ins) : Nat := (assemble l).length
def prep : List Ins := let a := size (prep1 0); let b := a + size prep2; prep1 a ++ prep2 ++ prep3 (b + size (prep3 0)) ++ [.lab 10, .jmp 10]
def prepBytes (n : Nat) : List UInt8 := pad LEN (assemble prep) ++ le8 n ++ pad (PREP - SAY) ("STOP: start".toList.flatMap fun c => [c.toNat.toUInt8, 0])
end Prep
end Code
/-- base.lean CODEDIR FONT [PREP] > IMAGE; PREP: a file for what runs before the base -/
def main (a : List String) : IO Unit := do
  let dir :: font :: more := a | throw (.userError "base.lean CODEDIR FONT [PREP]")
  let bytes := fun (f : String) => do return (← IO.FS.readBinFile f).toList
  let font ← bytes font; let ps ← Code.names.mapM fun n => bytes s!"{dir}/{n}.x86"; let a := Code.image font ps
  assert! ps.length ≤ (Code.BLOCKS - 8 - Code.TABLE) / 8 && font.length ≤ 65536 && font.length == 2 + 95 * (font.getD 0 0).toNat * (font.getD 1 0).toNat && a.length ≤ Code.W - Code.START && (Code.assemble (Code.start ++ Code.base)).length ≤ Code.TABLE - Code.START
  let a := Code.pad ((a.length + 7) / 8 * 8) a; let p := Code.Prep.prepBytes a.length; assert! p.length == Code.Prep.PREP
  for f in more do IO.FS.writeBinFile f ⟨p.toArray⟩
  (← IO.getStdout).write ⟨a.toArray⟩
