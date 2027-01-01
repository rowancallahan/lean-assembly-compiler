# How to run a program made by another compiler
Any raw machine code of 1 byte to 1 MiB runs in the sandbox; what it can do is limited by the rights that are typed, not by who made it. **Nothing in this folder is proved or trusted:** a mistake here breaks the program, not the system.

![ordinary programs, and one that wants out](screen.png)

1. Write `prog.c` with `#include "guest.h"` and an ordinary `main(argc, argv)`; `argv[1]` is the first typed word. In Rust: `#![no_std]`, see `count.rs`.
2. `guest/build.sh PROG prog.c` (gcc), `CC=clang guest/build.sh PROG prog.c -mavx2`, or `guest/build.sh PROG prog.rs`. Out comes a raw file for address 0x80000000.
3. Copy it into the first directory of partition 1, on another computer; the name has up to 8 letters. For an image: `mcopy -i IMAGE@@1M PROG ::/PROG`.
4. At the prompt: `r:2 w:3 PROG WORDS`. It may read partition 2 and write partition 3, nothing else. Without `r:` and `w:` it may only print.
5. `guest/test.py OUT`, after `sandbox/build.sh OUT ../nano`: all of this in QEMU, with gcc, clang and rustc (they must be in the PATH before the clang that Lean brings along: that one has no headers).

| where | what |
|---|---|
| 0x80000000 | the file: code and constants, read only. `_start` is its first byte |
| 0x801FF100 | its rights (`RIGHTS`), read only |
| 0x81000000 | the typed words, a 0 behind each, read only; rdi and rsi (length) at the start |
| 0x82000000 | 16 MiB, free (`OUTPUT`) |
| 0x88000000 | 44 MiB: `.data` (copied there from the file by `guest.c`), `.bss`, heap if you make one; the stack comes down from 0x8AC00000. `guest.ld` keeps 1 MiB for it. Code does not run here |

**Requests** (`guest.h`): `int 0x80`, number in rax, values in rdi and rsi, answer in rax: 0 yes, or a negative number as on Linux (`guest.h`). 0 finish, 1 read a block, 2 write a block, 3 print (4096 bytes at most), 4 start another program with rights within one's own, 5 flush. SSE and AVX work.

**What does not work:** ELF files; a libc, files by name, `malloc`; more than 1 MiB of code and constants; threads, signals, `fork`; C++ constructors and thread variables (`guest.ld` refuses them); code made at run time (a JIT); reading the keyboard; a clock by request; the network; more than 10 seconds for one command. The typed line has at most 200 letters: a longer input must lie in blocks that the program may read, as for `r:2 TINY`.

**What the theorems say of such a program.** They speak of all lists of bytes, so of these, too; what they rest on, and which instructions the model of ring 3 knows, stands in `SANDBOX.md`. An interrupt or a fault in the middle of an instruction with `rep` is in it (`code/Rep.lean`).

**The examples:** `hello.c`; `block.c` reads and writes a block; `tiny.c`, an interpreter for a small language, with functions, loops and a memory; `count.rs`; `hostile.c`, which wants out: blocks without a right, bad addresses, other requests, a program with more rights than its own, privileged instructions, `int n`, the address of the gate, code in the work memory, `rep movsb` over the border of its memory, an endless loop. In QEMU each was refused or stopped, and the disk was as before.
