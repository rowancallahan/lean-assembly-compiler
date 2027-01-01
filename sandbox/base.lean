/-! ## The base of the sandbox (GPL-2.0-only). build.sh puts the first part of start/base.lean, the assembler, in front of this text.
It is started by start/entry.S like the base of the trusted screen, and decides nothing: it does what the records of `sys` say, one after the other. Interrupts are off except while the firmware or a process runs. -/
/-! ### Where things lie: the window of 512 MiB from START on (start/base.lean and entry.S say where that is) -/
def TABLE : Nat := START + 0x4000      -- the places of the programs
def BLOCKS : Nat := START + 0x4100     -- the firmware's name for disks, and `STOP` for the screen
def WORD : Nat := START + 0x4120
def NAMES : Nat := START + 0x4140      -- six more names of protocols, 16 bytes each, see `flush`
def DEAD : Nat := START + 0x41A0      -- `STOP: the disk does not answer`
def RING : Nat := START + 0x8000       -- ring.S; from 0x3F00 on what ends a program of nano
def RINGLEN : Nat := 0x54C0
def GOPNAME : Nat := START + 0x4200    -- two names of protocols: the screen that can be drawn on, and the serial line
def SERNAME : Nat := START + 0x4210
def CELLS : Nat := 0x1307800           -- for sys, in W: width and height of the screen in pixels, 4 bytes each; 0: there is none
def FONTS : Nat := 0x1380000           -- for sys, in W: the letters for `paint` (look/), FONTLEN bytes
def FONTLEN : Nat := 441180
def PROGRAMS : Nat := START + 0x10000
def REC : Nat := START + 0x800000        -- the records, 2 MiB
def BUF : Nat := START + 0xA00000        -- one block
def V : Nat := START + 0xB00000          -- our own numbers, 8 bytes each, see below; from V + 0x1000 on copies of what the firmware has in its memory
def HANDLES : Nat := V + 0x10000
def DEV : Nat := V + 0x20000       -- for each disk 64 bytes: `this`, its number, its functions `read`, `write` and `flush`
def WORK : Nat := START + 0x1000000
def TOP : Nat := START + 0xE000000
def W : Nat := START + 0xE000000          -- the memory of sys.lean: 32 MiB, and behind it four processes of 64 MiB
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
def wipe := 25
def flush := 17
def glad := 18      -- cell 3 of sys: 0, the disk did it; -5, it did not
def sad := 19
def dead := 24
def block := 20
def ata := 21
def scsi := 22
def usb := 23
def look := 16      -- a key has been read, or not
def rect := 26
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
def X : Nat := 0x3000      -- V + X: 0 what HandleProtocol gives, 8 the name of the disk or of its parent, 16 .. 64 numbers, 64 DiskInfo, 128 the functions, 256 the packet, 384 what comes back, 512 the command, 1024 what the disk says about itself
/-- the functions of protocol `g` of the thing at X + 8: their place comes to X -/
def ask (l g : Nat) : List Ins := [.ld 1 11 (X + 8)] ++ real 2 (NAMES + 16 * g) ++ real 8 (V + X) ++ [.ld 0 11 (0x1000 + 152)] ++ gate l
/-- the name of disk r8, for `ask` -/
def handle : List Ins := [.ld 0 11 136, .cmp 8 0, .jcc atLeast stop, .shl 8 3, .num 3 HANDLES, .add 3 8, .ld 9 3 0, .st 11 (X + 8) 9]
def OLD : Nat := 0x42b526d35e948fe3      -- the first 8 bytes of the name that DiskInfo gives to the old IDE mode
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
  clock 122, [.st 11 152 0, .num 1 50000, .ld 0 11 (0x1000 + 248)], gate 123, good, clock 124, [.ld 1 11 152, .sub 0 1, .num 3 (W + 0x1300000), .st 3 8 0, .ld 0 11 112, .st 3 16 0, .ld 0 11 16, .num 1 W, .add 0 1, .st 3 24 0],
  -- what ends a program of nano
  [.num 12 (RING + 0x3F00), .num 13 (W + 0x1370000), .num 14 64, .adr 10 125, .jmp move, .lab 125], vars,
  -- the disks: LocateHandleBuffer, then for each HandleProtocol
  real 2 BLOCKS, real 9 (V + 136), real 10 (V + 144), [.num 1 2, .num 8 0, .ld 0 11 (0x1000 + 312)], gate 105, good,
  [.ld 8 11 136, .num 3 (W + 0x1300000), .st 3 0 8, .cmpi 8 601, .jcc atLeast stop, .shl 8 3, .ld 2 11 144], real 1 HANDLES, [.ld 0 11 48], gate 106, [.num 0 0, .st 11 152 0, .lab 107, .ld 1 11 152, .ld 0 11 136, .cmp 1 0, .jcc atLeast 110],
  [.shl 1 3, .num 3 HANDLES, .add 3 1, .ld 1 3 0], real 2 BLOCKS, real 8 (V + 160), [.ld 0 11 (0x1000 + 152)], gate 108, good,
  [.ld 2 11 160], peek 109 (V + 0x2200) 48, [.ld 2 11 0x2208], peek 111 (V + 0x2300) 48,
  [.ld 1 11 152, .shl 1 6, .num 3 DEV, .add 3 1, .ld 0 11 160, .st 3 0 0, .ld 0 11 0x2300, .st 3 40 0], low 0, [.st 3 8 0, .ld 0 11 0x2218, .st 3 16 0, .ld 0 11 0x2220, .st 3 24 0, .ld 0 11 0x2228, .st 3 32 0],
  [.ld 1 11 152, .num 0 48, .mul 1 0, .num 3 (W + 0x1300020), .add 3 1, .ld 0 11 0x2300, .st 3 0 0, .ld 0 11 0x2308, .st 3 8 0, .ld 0 11 0x2318, .st 3 16 0,      -- a disk for sys: 24 bytes of what the firmware says about it
    .ld 0 11 0x2200, .num 1 0x20001, .cmp 0 1, .jcc below 131, .ld 0 11 0x2320, .st 3 32 0, .ld 0 11 0x2328, .st 3 40 0, .lab 131],      -- at 32 its first block that begins a physical sector, at 40 how many blocks such a sector has: known from revision 2.1 of the protocol on (UEFI 2.10, 13.9), else zeros
  [.ld 8 11 152], handle, ask 128 1, [.cmpi 0 0, .jcc unequal 129, .ld 2 11 X], peek 130 (V + X + 64) 8, [.ld 0 11 (X + 64), .num 1 OLD, .cmp 0 1, .jcc unequal 129, .ld 1 11 152, .num 0 48, .mul 1 0, .num 3 (W + 0x1300020), .add 3 1, .num 0 1, .st 3 24 0, .lab 129],      -- at 24: 1 if it is in the old IDE mode
  [.ld 1 11 152, .lea 1 1 1, .st 11 152 1, .jmp 107, .lab 110],
  -- the screen, if the firmware has one to draw on, of 640 x 400 to 65535 x 32767 pixels: its protocol at V + 224, width and height at V + 232 and 240, its function Blt at 264 (UEFI 2.10, 12.9)
  [.num 0 0, .st 11 224 0, .st 11 248 0, .st 11 256 0, .st 11 168 0, .st 11 176 0], real 1 GOPNAME, [.num 2 0], real 8 (V + 168), [.ld 0 11 (0x1000 + 320)], gate 360,
  [.cmpi 0 0, .jcc unequal 365, .ld 2 11 168], peek 361 (V + 0x2400) 32, [.ld 2 11 0x2418], peek 362 (V + 0x2500) 16, [.ld 2 11 0x2508], peek 363 (V + 0x2600) 16,
  [.ld 0 11 0x2604], low 0, [.cmpi 0 640, .jcc below 365, .cmpi 0 65536, .jcc atLeast 365, .ld 1 11 0x2604, .shr 1 32, .cmpi 1 400, .jcc below 365, .cmpi 1 32768, .jcc atLeast 365,
    .st 11 232 0, .st 11 240 1, .ld 0 11 0x2604, .num 3 (W + CELLS), .st 3 0 0, .ld 0 11 168, .st 11 224 0, .ld 0 11 0x2410, .st 11 264 0, .lab 365],
  -- the serial line, for what is printed once the screen is drawn by us: its protocol at V + 248, its function Write at 280 (UEFI 2.10, 12.8)
  real 1 SERNAME, [.num 2 0], real 8 (V + 176), [.ld 0 11 (0x1000 + 320)], gate 366,
  [.cmpi 0 0, .jcc unequal 368, .ld 2 11 176], peek 367 (V + 0x2400) 48, [.ld 0 11 176, .st 11 248 0, .ld 0 11 0x2428, .st 11 280 0, .lab 368],
  -- the letters
  [.num 3 TABLE, .ld 12 3 56, .num 13 (W + FONTS), .num 14 FONTLEN, .adr 10 369, .jmp move, .lab 369], vars,
  -- the first record: `sys`, on 512 bytes
  [.num 3 REC, .st 11 0 3, .num 0 (512 * 4294967296), .st 3 0 0, .num 0 (3 * 4294967296), .st 3 8 0, .lea 3 3 16, .st 11 216 3, .jmp loop]]
/-- a and the length c, both below 2^32, lie in W? -/
def inside (a c : Reg) : List Ins := [.mov 0 a, .add 0 c, .cmpi 0 (SIZE + 1), .jcc atLeast stop]
/-- disk r8, block rcx + 2^32 * rdx: the first arguments of its functions; rbx: its place in DEV -/
def device : List Ins := [.ld 0 11 136, .cmp 8 0, .jcc atLeast stop, .shl 8 6, .num 3 DEV, .add 3 8, .mov 8 2, .shl 8 32, .or 8 1, .ld 1 3 0, .ld 2 3 8, .num 9 512] ++ real 10 BUF
/-- the record's numbers: disk, block -/
def again : List Ins := [.ld 8 11 184, .ld 1 11 192, .ld 2 11 200]
/-- before each block that is read or written: is disk [V + 184] still the one that was found at the start? Somebody may have pulled out the USB stick and put in another one. The firmware is asked for the disk once more, by its handle -/
def there (l : Nat) : List Ins := [.ld 8 11 184] ++ handle ++ [.ld 1 11 (X + 8)] ++ real 2 BLOCKS ++ real 8 (V + X) ++ [.ld 0 11 (0x1000 + 152)] ++ gate l
/-- it knows the handle no more, or names another place, or it is no whole disk but a partition (byte 6 of what the firmware says about it, UEFI 2.10, 13.9): stop -/
def itself : List Ins := good ++ [.ld 8 11 184, .shl 8 6, .num 3 DEV, .add 3 8, .ld 0 3 40, .shl 0 8, .shr 0 56, .cmpi 0 0, .jcc unequal stop, .ld 0 3 0, .ld 1 11 X, .cmp 0 1, .jcc unequal stop]
/-- go on only if the firmware said 0; else the answer is -5 -/
def sure : List Ins := [.cmpi 0 0, .jcc unequal sad]
/-! ### 14: all that was written to disk a is to be on it
The function `FlushBlocks` of a disk sends nothing in EDK2's drivers for SATA, USB and SCSI, and says that all is well (AtaBus.c, UsbMassImpl.c, ScsiDisk.c, tag edk2-stable202402); those for NVMe and virtio send it. So the order goes past these drivers, to the one below: FLUSH CACHE or FLUSH CACHE EXT for ATA (ACS-3, 7.10, 7.11), SYNCHRONIZE CACHE(10) for SCSI and USB (SBC-3, 5.18; USB Mass Storage Bulk-Only 1.0). A disk of another kind, and one that reports an error: 2. -/
def kindOf (n l : Nat) : List Ins := [.num 1 n, .cmp 0 1, .jcc equal l]
/-- `n` bytes at V + X + `a` go to, or come from, end point [X + `e`] of a USB disk, in at most `t` ms -/
def bulk (l e a n t : Nat) : List Ins := [.ld 0 11 (X + 136), .st 11 (X + 672) 0, .num 0 t, .st 11 (X + 680) 0] ++ real 1 (V + X + 712) ++ [.st 11 (X + 688) 1, .num 0 n, .st 11 (X + 704) 0] ++ real 8 (V + X + a) ++ real 9 (V + X + 704) ++ real 10 (V + X + 672) ++
  [.ld 1 11 X, .ld 2 11 (X + e), .ld 0 11 112, .lea 0 0 0x5400] ++ gate l ++ sure ++ [.ld 0 11 (X + 704), .cmpi 0 n, .jcc unequal sad]
def flushes : List Ins := List.flatten [
  [.lab flush, .st 11 184 8, .num 0 0, .num 3 (V + X), .num 2 (V + X + 1536), .lab 240, .st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 240], handle,
  ask 241 0, [.cmpi 0 0, .jcc equal block], ask 242 1, sure, [.ld 2 11 X, .st 11 (X + 16) 2], peek 243 (V + X + 64) 48, [.ld 0 11 (X + 64)],
  kindOf 0x4a4d5d3f3ab14680 block, kindOf 0x45af4abc9e498932 ata, kindOf 0x41d9ea3608f74baa scsi, kindOf 0x47b5c11acb871572 usb, [.jmp sad],      -- the names of the kinds: NVMe, AHCI, SCSI, USB; not the old IDE, where nothing is written
  [.lab block, .ld 8 11 184, .num 1 0, .num 2 0], device, [.ld 0 3 32], gate 217, sure, [.jmp glad],
  -- ATA: its port, what it says about itself, and the controller above it
  [.lab ata, .ld 1 11 (X + 16)], real 2 (V + X + 24), real 8 (V + X + 32), [.ld 0 11 (X + 64 + 40)], gate 244, sure,
  [.num 0 512, .st 11 (X + 40) 0, .ld 1 11 (X + 16)], real 2 (V + X + 1024), real 8 (V + X + 40), [.ld 0 11 (X + 64 + 24)], gate 245, sure,
  ask 246 2, sure, [.ld 0 11 X, .st 11 (X + 48) 0], real 1 (NAMES + 48), real 2 (V + X + 48), real 8 (V + X + 8), [.ld 0 11 (0x1000 + 184)], gate 247, sure,
  ask 248 3, sure, [.ld 2 11 X], peek 249 (V + X + 128) 16,
  real 1 (V + X + 384), [.st 11 (X + 256) 1], real 1 (V + X + 512), [.st 11 (X + 264) 1, .num 0 300000000, .st 11 (X + 272) 0, .num 0 2, .st 11 (X + 304) 0],      -- 30 seconds; no data
  [.ldb 0 11 (X + 1024 + 167), .shr 0 5, .num 1 1, .and 0 1, .mov 1 0, .add 0 1, .add 0 1, .lea 0 0 0xE7, .stb 11 (X + 514) 0],      -- word 83, bit 13: it knows FLUSH CACHE EXT, 0xEA; else 0xE7
  [.ld 0 11 (X + 32)], low 0, [.cmpi 0 0xFFFF, .jcc unequal 250, .num 0 0, .lab 250, .shl 0 4, .lea 0 0 0xE0, .stb 11 (X + 519) 0],
  real 9 (V + X + 256), [.num 10 0, .ld 1 11 X, .ld 2 11 (X + 24), .ld 8 11 (X + 32)], low 2, low 8, [.ld 0 11 (X + 136)], gate 251, sure,
  [.ldb 0 11 (X + 386), .num 1 0x21, .and 0 1], sure, [.jmp glad],      -- its status: no error, no fault
  -- SCSI
  [.lab scsi], ask 252 4, sure, [.ld 2 11 X], peek 253 (V + X + 128) 40, [.num 0 0x35, .stb 11 (X + 512) 0, .num 0 300000000, .st 11 (X + 256) 0], real 1 (V + X + 384), [.st 11 (X + 280) 1], real 1 (V + X + 512), [.st 11 (X + 288) 1, .num 0 0x200000000A, .st 11 (X + 304) 0],
  real 2 (V + X + 256), [.num 8 0, .ld 1 11 X, .ld 0 11 (X + 160)], gate 254, sure, [.ldb 0 11 (X + 306), .ldb 1 11 (X + 307), .or 0 1], sure, [.jmp glad],      -- the status of the adapter, and that of the disk
  -- USB: the interface must speak Bulk-Only (0x50); its first end points for bulk data, one in, one out
  [.lab usb], ask 255 5, sure, [.ld 2 11 X], peek 256 (V + X + 128) 104, real 2 (V + X + 896), [.ld 1 11 X, .ld 0 11 (X + 128 + 64)], gate 257, sure, [.ldb 0 11 (X + 903), .cmpi 0 0x50, .jcc unequal sad],
  [.lab 258, .ld 2 11 (X + 736), .ldb 0 11 (X + 900), .cmp 2 0, .jcc atLeast 262], real 8 (V + X + 928), [.ld 1 11 X, .ld 0 11 (X + 128 + 72)], gate 259, sure,
  [.ld 2 11 (X + 736), .lea 2 2 1, .st 11 (X + 736) 2, .ldb 0 11 (X + 931), .num 1 3, .and 0 1, .cmpi 0 2, .jcc unequal 258, .ldb 0 11 (X + 930), .cmpi 0 128, .jcc below 260, .ld 1 11 (X + 720), .cmpi 1 0, .jcc unequal 258, .st 11 (X + 720) 0, .jmp 258],
  [.lab 260, .ld 1 11 (X + 728), .cmpi 1 0, .jcc unequal 258, .st 11 (X + 728) 0, .jmp 258, .lab 262, .ld 0 11 (X + 720), .cmpi 0 0, .jcc equal sad, .ld 0 11 (X + 728), .cmpi 0 0, .jcc equal sad],
  [.num 0 0x53594E4343425355, .st 11 (X + 512) 0, .num 0 0x350A, .stb 11 (X + 526) 0, .shr 0 8, .stb 11 (X + 527) 0], bulk 263 728 512 31 3000, bulk 264 720 384 13 30000,      -- the command, `USBC` and a number; then its status, `USBS` and the number
  [.ld 0 11 (X + 384), .num 1 0x53594E4353425355, .cmp 0 1, .jcc unequal sad, .ldb 0 11 (X + 396)], sure, [.jmp glad]]
/-- zeros, 32 bytes at a time, from rbx up to rdx, and up to 24 bytes behind it; rax is 0 -/
def fill (l : Nat) : List Ins := [.lab l, .st 3 0 0, .st 3 8 0, .st 3 16 0, .st 3 24 0, .lea 3 3 32, .cmp 3 2, .jcc below l]
def zeros (l a b : Nat) : List Ins := [.num 3 a, .num 2 b] ++ fill l
def kinds : List (Nat × Nat) := [(1, copy), (2, poke), (3, run), (4, load), (5, key), (6, store), (8, print), (9, enter), (10, forward), (11, zero), (12, poll), (13, boss), (14, flush), (15, load), (16, wipe), (17, rect)]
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
  [.lab run, .cmpi 8 7, .jcc atLeast stop, .cmpi 1 (0x100000 + 1), .jcc atLeast stop, .st 11 8 8, .num 9 TABLE, .mov 0 8, .shl 0 3, .add 9 0, .ld 9 9 0, .num 7 W, .mov 6 1, .num 2 WORK, .num 4 TOP, .mov 0 8, .num 8 (W + 0x200000), .cmpi 0 0, .jcc unequal 203, .num 8 REC, .lab 203, .adr 15 back, .num 0 TOP, .jr 9, .even, .lab back],
  vars, [.ld 8 11 8, .num 3 (W + 0x1200000), .cmpi 8 0, .jcc equal 204, .cmpi 7 0, .jcc unequal stop, .st 3 8 6, .jmp loop],      -- each program must end well
  [.lab 204, .cmpi 7 0, .jcc unequal stop, .cmpi 6 0, .jcc equal stop, .num 3 REC, .st 11 0 3, .add 3 6, .st 11 216 3, .jmp loop],      -- `sys`: its output are the next records
  -- 4, 15 and 6: block b + 2^32 * c of disk a to 0x1320000, or from there. 6 writes nothing on a disk in the old IDE mode: the firmware's driver for it (EDK2, IdeMode.c, AtaUdmStatusWait) may miss an error, and says that all is well. An error of a disk stops the machine at 4, with a word about it; at 6, 14 and 15 it goes to cell 3, and at 15 the block is zeros then: what a driver leaves of a failed read may be anything, also old blocks from its own memory
  [.lab load, .st 11 184 8, .st 11 192 1, .st 11 200 2, .st 11 208 9, .num 0 0, .num 3 BUF, .num 9 (BUF + 512), .lab 230, .st 3 0 0, .lea 3 3 8, .cmp 3 9, .jcc below 230], there 267, itself, again, device, [.ld 0 3 16], gate 207,
  [.st 11 192 0, .cmpi 0 0, .jcc equal 231, .ld 9 11 208, .cmpi 9 4, .jcc equal dead, .num 0 0], zeros 266 BUF (BUF + 512), [.lab 231, .num 12 BUF, .num 13 (W + 0x1320000), .num 14 512, .adr 10 232, .jmp move, .lab 232], vars, [.ld 9 11 208, .cmpi 9 4, .jcc equal loop, .ld 0 11 192], sure, [.jmp glad],
  [.lab store, .st 11 184 8, .st 11 192 1, .st 11 200 2, .num 12 (W + 0x1320000), .num 13 BUF, .num 14 512, .adr 10 208, .jmp move, .lab 208], vars, [.ld 8 11 184], handle, ask 235 1, [.cmpi 0 0, .jcc unequal 237, .ld 2 11 X], peek 236 (V + X + 64) 8, [.ld 0 11 (X + 64)], kindOf OLD sad, [.lab 237], there 268, itself, again, device, [.ld 0 3 24], gate 209, sure, [.jmp glad],
  [.lab sad, .num 0 0xFFFFFFFFFFFFFFFB, .jmp 233, .lab glad, .num 0 0, .lab 233, .num 3 (W + 0x1200018), .st 3 0 0, .jmp loop],
  flushes,
  -- 5: wait for a key; 12: look for one. 0 if there is none
  [.lab key], real 2 (V + 64), real 8 (V + 96), [.num 1 1, .ld 0 11 (0x1000 + 96)], gate 210, [.lab poll], real 2 (V + 104), [.ld 1 11 72, .ld 0 11 56], gate 211,
  [.ld 1 11 104, .shl 1 32, .shr 1 48, .cmpi 0 0, .jcc equal look, .num 1 0, .lab look, .num 3 (W + 0x1200010), .st 3 0 1, .jmp loop],
  -- 8: print the text at a, letters of 2 bytes with a 0 at the end, in colour b. An error of the output is ignored: no program may stop the machine by printing
  -- once a rectangle has been drawn (17), the firmware's text output would write over it: then the text goes to the serial line only
  [.lab print, .cmpi 8 OWN, .jcc atLeast stop, .ld 0 11 256, .cmpi 0 0, .jcc unequal 345, .st 11 184 8, .mov 2 1, .ld 1 11 88, .ld 0 11 120], gate 212, [.ld 2 11 184, .num 0 W, .add 2 0, .ld 0 11 16, .add 2 0, .ld 1 11 88, .ld 0 11 80], gate 213, [.jmp loop],
  -- the low bytes of the letters go to V + 0x8000 (they are ASCII, and 0 ends the text), then to the serial line
  [.lab 345, .num 12 W, .add 12 8, .num 13 (V + 0x8000), .num 14 0, .lab 346, .cmpi 14 0x8000, .jcc atLeast stop, .ldb 0 12 0, .cmpi 0 0, .jcc equal 347, .stb 13 0 0, .lea 12 12 2, .lea 13 13 1, .lea 14 14 1, .jmp 346,
    .lab 347, .ld 0 11 248, .cmpi 0 0, .jcc equal loop, .st 11 272 14, .ld 1 11 248], real 2 (V + 272), real 8 (V + 0x8000), [.ld 0 11 280], gate 349, [.jmp loop],
  -- 17: a rectangle of c >> 16 lines of c & 0xFFFF pixels to the place b & 0xFFFF, b >> 16 of the screen. a < 2^31: from the memory of sys at a, 4 bytes a pixel, blue first, line after line;
  -- else from the screen itself, at a & 0xFFFF, (a >> 16) & 0x7FFF, and only upwards: OVMF's Blt loses the first line of a copy that goes down or sideways. Nothing comes from the screen into memory. Out of the screen or of the memory: stop. Blt's arguments 5 to 10 at V + 0x2700 + 8: sy dx dy w h delta
  [.lab rect, .ld 0 11 224, .cmpi 0 0, .jcc equal stop, .mov 12 2, .shl 12 48, .shr 12 48, .mov 13 2, .shr 13 16, .cmpi 12 0, .jcc equal stop, .cmpi 13 0, .jcc equal stop,
    .mov 6 1, .shl 6 48, .shr 6 48, .mov 7 1, .shr 7 16, .mov 0 6, .add 0 12, .ld 9 11 232, .cmp 9 0, .jcc below stop, .mov 0 7, .add 0 13, .ld 9 11 240, .cmp 9 0, .jcc below stop,
    .num 3 (V + 0x2700), .mov 0 8, .shr 0 31, .cmpi 0 0, .jcc unequal 340,
    .mov 0 12, .mul 0 13, .shl 0 2, .add 0 8, .cmpi 0 (SIZE + 1), .jcc atLeast stop, .num 0 0, .st 3 8 0, .mov 0 12, .shl 0 2, .st 3 48 0,
    .num 2 W, .add 2 8, .ld 0 11 16, .add 2 0, .num 8 2, .num 9 0, .jmp 341,
    .lab 340, .mov 9 8, .shl 9 48, .shr 9 48, .mov 10 8, .shr 10 16, .shl 10 49, .shr 10 49,
    .mov 0 9, .add 0 12, .ld 1 11 232, .cmp 1 0, .jcc below stop, .mov 0 10, .add 0 13, .ld 1 11 240, .cmp 1 0, .jcc below stop,
    .cmp 7 10, .jcc atLeast stop, .st 3 8 10, .num 0 0, .st 3 48 0, .num 2 0, .num 8 3,
    .lab 341, .st 3 16 6, .st 3 24 7, .st 3 32 12, .st 3 40 13, .ld 0 11 264, .st 3 0 0, .num 0 1, .st 11 256 0, .ld 1 11 224],
  real 10 (V + 0x2700), [.ld 0 11 112, .lea 0 0 0x5440], gate 342, good, [.jmp loop],
  -- 9: into ring 3: context at a, page tables at b. The processor marks in the tables what it has used (bit 5) and written (bit 6, Intel SDM 3A, 4.8); then these two bits become 0 again, as `boxtables` has made them: the tables are the same after each run
  [.lab enter, .num 0 OWN, .cmp 8 0, .jcc atLeast stop, .cmp 1 0, .jcc atLeast stop, .num 0 W, .add 8 0, .mov 2 1, .add 2 0, .ld 0 11 16, .add 2 0, .mov 1 8, .st 11 184 2, .ld 14 11 112, .adr 15 224, .jr 14, .lab 224], vars,
  [.ld 3 11 184, .ld 0 11 16, .sub 3 0, .mov 2 3, .num 0 16384, .add 2 0, .num 1 0xFFFFFFFFFFFFFF9F, .lab 225, .ld 0 3 0, .and 0 1, .st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 225, .jmp loop],
  -- 10: an interrupt for the firmware, number a
  [.lab forward, .cmpi 8 256, .jcc atLeast stop, .shl 8 2, .ld 0 11 112, .add 0 8, .lea 0 0 0x5000], gate 214, [.jmp loop],
  -- 13: c bytes from a to BOSS + b
  [.lab boss], inside 8 2, [.cmpi 1 0x20000, .jcc atLeast stop, .num 0 W, .add 8 0, .ld 0 11 16, .add 8 0, .mov 0 8, .mov 8 2, .mov 2 0, .ld 0 11 112, .add 1 0, .ld 0 11 48], gate 216, [.jmp loop],
  -- 11: c bytes from a on become 0
  [.lab zero], inside 8 2, [.num 0 W, .add 8 0, .mov 3 8, .add 3 2, .num 0 0, .lab 215, .cmp 8 3, .jcc atLeast loop, .st 8 0 0, .lea 8 8 8, .jmp 215],
  -- 16: what is left here of the command becomes 0: the records behind the last one, the block, the key, the arguments of the last record, what was asked for a flush, the memory of nano's programs. What stays: the records of the prompt itself, and our own places
  [.lab wipe, .num 0 0, .st 11 8 0, .st 11 96 0, .st 11 104 0, .st 11 184 0, .st 11 192 0, .st 11 200 0, .st 11 208 0], zeros 226 (V + X) (V + X + 1536), zeros 227 BUF (BUF + 512), zeros 228 WORK TOP, [.st 11 272 0], zeros 348 (V + 0x8000) (V + 0x10000), [.ld 3 11 216, .num 2 (REC + 0x200000)], fill 229,
  [.ld 3 11 112, .lea 3 3 0xA000, .lea 2 3 0x17000], fill 265, [.jmp loop],      -- in BOSS: the registers of the last process, and the stack of ring.S
  -- r14 bytes from r12 to r13, then to r10: eight at a time, the rest one by one
  [.lab move, .cmpi 14 8, .jcc below 220, .ld 0 12 0, .st 13 0 0, .lea 12 12 8, .lea 13 13 8, .num 0 8, .sub 14 0, .jmp move],
  [.lab 220, .cmpi 14 0, .jcc equal 221, .ldb 0 12 0, .stb 13 0 0, .lea 12 12 1, .lea 13 13 1, .num 0 1, .sub 14 0, .jmp 220, .lab 221, .jr 10],
  -- something is not as it must be: a word on the screen, and no more
  [.lab dead], vars, real 2 DEAD, [.jmp 234, .lab stop], vars, real 2 WORD, [.lab 234, .ld 1 11 88, .ld 0 11 80], gate 222, [.lab 223, .jmp 223]]
/-- the programs, in the order of sys.lean's numbers -/
def names : List String := ["sys", "show", "words", "fat", "boxtables", "boxgates", "paint"]
def pad (n : Nat) (l : List UInt8) : List UInt8 := l ++ List.replicate (n - l.length) 0
def up16 (n : Nat) : Nat := (n + 15) / 16 * 16
def spots (a : Nat) : List (List UInt8) → List Nat | [] => [] | p :: ps => a :: spots (a + up16 p.length) ps
/-- UEFI 2.10: the name of the protocol for disks; "STOP"; then the names for `flush`: a disk of virtio (OvmfPkg), DiskInfo (PI 1.8), device path, ATA pass-through, SCSI, USB -/
def oldPhrases : List UInt8 := pad 64 (pad 32 [0x21, 0x5b, 0x4e, 0x96, 0x59, 0x64, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b] ++ [83, 0, 84, 0, 79, 0, 80, 0, 0, 0]) ++
  [0x10, 0x0, 0x92, 0xfa, 0x85, 0x67, 0x41, 0x49, 0xb6, 0xec, 0x49, 0x8c, 0x57, 0x9f, 0x16, 0xa] ++ [0x7f, 0xa6, 0x32, 0xd4, 0xdc, 0x14, 0x4b, 0x48, 0xb3, 0xbb, 0x3f, 0x2, 0x91, 0x84, 0x93, 0x27] ++ [0x91, 0x6e, 0x57, 0x9, 0x3f, 0x6d, 0xd2, 0x11, 0x8e, 0x39, 0x0, 0xa0, 0xc9, 0x69, 0x72, 0x3b] ++ [0xf0, 0xe7, 0x3d, 0x1d, 0x7, 0x8, 0x4f, 0x42, 0xaa, 0x69, 0x11, 0xa5, 0x4e, 0x19, 0xa4, 0x6f] ++ [0xe6, 0x47, 0x2f, 0x93, 0x62, 0x23, 0x2, 0x40, 0x80, 0x3e, 0x3c, 0xd5, 0x4b, 0x13, 0x8f, 0x85] ++ [0xd6, 0x68, 0x2f, 0x2b, 0xd2, 0xc, 0xcf, 0x44, 0x8e, 0x8b, 0xbb, 0xa2, 0xb, 0x1b, 0x5b, 0x75] ++ "STOP: the disk does not answer".toList.flatMap (fun c => [c.toNat.toUInt8, 0]) ++ [0, 0]
/-- at BLOCKS + 0x100: the names of the protocols of the screen (GOP) and of the serial line, UEFI 2.10, 12.9 and 12.8 -/
def phrases : List UInt8 := pad 0x100 oldPhrases ++ [0xde, 0xa9, 0x42, 0x90, 0xdc, 0x23, 0x38, 0x4a, 0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a] ++ [0x6f, 0xcf, 0x25, 0xbb, 0xd4, 0xf1, 0xd2, 0x11, 0x9a, 0x0c, 0x00, 0x90, 0x27, 0x3f, 0xc1, 0xfd]
def image (ring fonts : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  pad (TABLE - START) (assemble (start ++ base)) ++ (pad (BLOCKS - TABLE) ((spots PROGRAMS (ps ++ [fonts])).flatMap le8) ++ (pad (RING - BLOCKS) phrases ++ (pad (PROGRAMS - RING) ring ++ (ps ++ [fonts]).flatMap fun p => pad (up16 p.length) p)))
-- PREP
end Code
/-- CODEDIR RING PREP FONTS > IMAGE; PREP: what runs before the base (`Prep` in start/base.lean) -/
def main (a : List String) : IO Unit := do
  let [dir, ring, prep, fonts] := a | throw (.userError "CODEDIR RING PREP FONTS")
  let bytes := fun (f : String) => do return (← IO.FS.readBinFile f).toList
  let ring ← bytes ring; let ps ← Code.names.mapM fun n => bytes s!"{dir}/{n}.x86"; let fonts ← bytes fonts; let a := Code.image ring fonts ps
  let labs := (Code.start ++ Code.base).filterMap fun i => match i with | .lab n => some n | _ => none
  assert! labs.eraseDups.length == labs.length      -- no label twice
  assert! ((Code.start ++ Code.base).all fun i => match i with | .jmp l | .jcc _ l | .adr _ l => labs.contains l | _ => true)
  assert! ps.length == 7 && fonts.length == Code.FONTLEN && ring.length == Code.RINGLEN && a.length ≤ Code.REC - Code.START && (Code.assemble (Code.start ++ Code.base)).length ≤ Code.TABLE - Code.START
  let a := Code.pad ((a.length + 7) / 8 * 8) a; let p := Code.Prep.prepBytes a.length; assert! p.length == Code.Prep.PREP
  IO.FS.writeBinFile prep ⟨p.toArray⟩; (← IO.getStdout).write ⟨a.toArray⟩
