<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Linux adapter: details
Measured 2027-01-01 on Ubuntu 24.04, Linux 6.18, x86-64 in a virtual machine, gcc 13.3, musl 1.2.4, busybox 1.36.1, go 1.27, rustc 1.100. "Memory" marks what I only remember.

## 1. Where it sits
* **(a)** Safety: `spec/Sandbox.lean` 46–63; `SANDBOX.md`, "Which code": any bytes. The adapter is the started program and holds the rights. It cannot protect itself: program and adapter share one memory.
* **(b)** `sys.lean`: a starter waits until its child ends, sees only the status (`over`), and no request touches the child's memory. Needed: run-until-stop (answer: why, and the registers), copy from and to the child, set its registers, give it memory. The child gets empty rights; its own `int 0x80` must go to the parent too. Argument that the typed rights still hold: a child's rights are within the parent's, so the parent could do itself whatever it hands over. This argument is not a proof. Gain: the program cannot damage the adapter; "this program may read `a.txt`" becomes possible, as good as the adapter's code. Price: two switches per call and a copy; 64 MiB per process, four deep.
* **(c)** `sys.lean` is compiled by nano and has the proofs. Descriptors, paths, ELF and memory calls would all enter them.

## 2. How `syscall` arrives
EFER.SCE = 0 (`ring.S` line 64), so `syscall` is #UD, vector 6 (memory: SDM vol. 2, SYSCALL). `left` in `sys.lean` sends every number below 32 to `over`: stopped.

**K1 in more detail.** Real `syscall` changes rax, rcx (= next address), r11 (= flags) and nothing else; no stack use. K1 enters the handler with all registers as they were, and rip, rcx, r11, number in the save place. The handler moves to its own stack before any push (the 128 bytes below rsp belong to the program), saves the flags, looks at the bytes at rip (`0F 05`: a call; `0F A2`: `cpuid`; `0F 31`: `rdtsc`; anything else: stop), answers, restores the flags, and jumps to rip + 2. It needs no kernel call to return. A fault inside the handler would loop until the 10 s end; the handler should mark "inside" and `finish` then.

**The byte patch, `0F 05` → `CD 80`.** Wrong because:
* the pair also stands in constants and inside other instructions. `python3 -I try/count.py` (pairs in executable segments / `syscall` instructions by objdump): musl 39/39, glibc 113/109, lua 155/148, sqlite 191/184, Go 43/39, Rust 134/131, busybox 317/302, doppio 6/6;
* finding instruction borders needs a disassembly that can be wrong for data in code and for jumps into the middle;
* `CD 80` is LeanBox's own request gate (point 3 of `ADAPTER.md`), so the kernel needs a flag per process anyway; and a program that uses Linux's 32-bit `int 0x80` (other numbers) would look the same. None of the programs above has one (same script).

Rewriting to `call *%rax` with code at address 0 (zpoline, USENIX ATC 2023; memory) needs page 0 mapped. Not wanted.

**RISC-V:** `ecall` from user mode always traps; nothing is switched off. The restricted box uses it for its own requests (memory), so it needs the same "this is a Linux program" flag.

**Time per call.** Not measured in LeanBox (a program has no clock; measure from the host). A reflected call costs about what a request that reads no disk costs: a trap, `ring.S` (XSAVE, XRSTOR, `cr3` loaded with no PCID and no global pages, so an empty TLB), one run of `sys`, and back. I expect microseconds (a guess). For scale, a Linux system call on this machine: 79 ns. A file read costs more: one request per 512-byte block, so the adapter needs a cache.

## 3. What simple programs ask
`strace -f PROGRAM`, without `execve`. M musl cat, G glibc cat, B busybox `cat sort grep wc cp ls`, P `busybox sh -c 'cat in | wc -l'`, L lua, S a sqlite program, Go, R Rust (static glibc), D doppio (`checker/bin/doppio` of `leanprover/doppio`). L and S are C programs linked with `liblua5.4.a`, `libsqlite3.a`.

Right: **r** = read blocks, **w** = write blocks, **-** = none. "const" = trivial constant.

| call | who | class | smallest right answer | right | refused |
|---|---|---|---|---|---|
| exit_group, exit | all | const | request 0 | - | |
| arch_prctl (SET_FS) | M G B P L S Go R | start | K2 | - | others EINVAL |
| set_tid_address | M G B P L S R | start | 1 | - | |
| set_robust_list | G B P L S R | start | 0 (one thread) | - | |
| rseq | G B P L S R | start | | - | ENOSYS |
| prlimit64 | G B P L S Go R | const | stack size | - | setting: EPERM |
| readlinkat | G B P L S R | const | | - | ENOENT |
| getuid (and gid) | B P | const | 0 | - | |
| getpid, getppid, gettid | P S Go R | const | 1 | - | |
| uname | P Go | const | fixed text | - | |
| getcwd | S | const | `/` | - | |
| ioctl | M B(ls) | const | | - | ENOTTY |
| prctl | B P Go | const | | - | EINVAL |
| brk | M G B P L S R | memory | move the end within the area | - | unchanged end |
| mmap | Go R D | memory; file | fresh zeros, or a private copy of the file | r | ENOMEM; shared and writable EACCES |
| munmap, madvise | Go D | memory | 0 | - | |
| mprotect | G B P L S R | memory | 0, but nothing becomes read only; to executable: K3 | - | |
| open, openat | all | file read | descriptor of a file in the given directory | r | ENOENT; for writing EROFS |
| read, readv, pread64 | all | file read | bytes, position | r | EBADF |
| close | B P L S Go R | file read | 0 | - | EBADF |
| fstat, newfstatat, statx | G B P L S R | file read | type, size | r | ENOENT |
| lseek | B(ls) | file read | new position | - | ESPIPE |
| getdents64 | B(ls) | file read | names of the directory | r | ENOTDIR |
| fcntl | S Go | file read | flags | - | EINVAL |
| sendfile | B P | file read + output | copy to output | r | EINVAL |
| write, writev | all | file write | 1, 2: request 3; files later | w | EBADF, EROFS |
| copy_file_range | Go | file write | | r w | ENOSYS |
| poll | R | const | std fds are open | - | |
| rt_sigaction, sigaltstack | P Go R | const | 0; signals never come | - | |
| rt_sigprocmask, rt_sigreturn | Go P | processes | | | ENOSYS / stop |
| getrandom | G B P L S R | random | `rdrand` (works in ring 3, `SANDBOX.md`) | - | ENOSYS |
| time, clock_gettime | L, B(ls), any | time | a constant; not seen by strace | - | |
| nanosleep | Go | time | | - | ENOSYS |
| sched_getaffinity | Go R | const | one processor | - | |
| clone, wait4, pipe2, dup2 | P | processes | | | ENOSYS |
| clone, futex, epoll*, eventfd2 | Go | threads | | | ENOSYS |
| dup, dup2 | glibc `perror` | const | the same open file | - | EBADF |

So: single-threaded C programs and Rust are in reach; Go and pipes in a shell are not without threads or processes.
An unknown call must be seen: `try/table.c` prints `table: unknown call N` and answers ENOSYS (tested in `try/test.sh`). Not in the table: `poll`, `sched_getaffinity`, `time`, `getcwd`, `uname`, `getdents64`; so Rust, Go, lua, sqlite and `ls` are not served yet.

## 4. How a Linux program starts
`readelf -lW`:
* **Segments.** musl, glibc, lua, sqlite, Go, busybox: ET_EXEC at 0x400000. doppio: also 0x20000000 and 0x30000000, so K3 as written does not hold it. Rust with `crt-static`: ET_DYN (static-PIE), can go anywhere that is writable and executable.
* **Why not today.** `boxtables` maps four areas, code 2 MiB read and execute, the rest not executable (`git show cdec48c6:Testing/programs/drivers/nano/boxtables.lean`). The file of a program is at most 1 MiB, a started child's code at most 0x1FF000 bytes (`sys.lean`). Sizes here: busybox 2.1 MB, sqlite program 2.8 MB, doppio 5.0 MB; musl cat 40 KB.
* **K3.** BOSS lies below 2 GiB at a place that the firmware chooses. If it is in the first GiB, its entry and the new ones share one table; if it overlaps the new area, `boxtables` must refuse. Page 0 stays unmapped. Requests keep taking addresses of the old areas: the adapter copies through one of them, `sys.lean`'s `spot` stays.
* **Stack:** argc, argv, 0, envp, 0, auxv. The experiment gives AT_PHDR, AT_PHENT, AT_PHNUM, AT_PAGESZ, AT_ENTRY, AT_RANDOM, AT_HWCAP, ids, AT_SECURE. rsp 16-byte aligned. doppio has no segment with its program headers: AT_PHDR 0. LeanBox gives the words that were typed; there is no environment.
* **FS base.** `ring.S` lines 198–200 and `cr4_new` (line 48, bit 16 off). Who saves it: only the kernel can set it (K2), so the context holds it and nothing has to be read back. A program may still load `fs` and lose it, as on Linux.
* **No vDSO:** no AT_SYSINFO_EHDR; libc then uses `syscall`.
* **`cpuid`, `rdtsc`.** `SANDBOX.md`, "Switched off". Instructions found: `cpuid` musl 0, doppio 0, Go 3, glibc programs 42–44. Run with both faults (`try/test.sh`): musl passes, glibc and busybox crash; only `cpuid` a fault: glibc still crashes. `rdtsc` alone a fault (a small `prctl(PR_SET_TSC)` wrapper): Go crashes, the glibc programs run. The adapter cannot ask the processor either, so it answers from a fixed table for a plain x86-64.
* **AVX.** XCR0 = 7, state kept and clean at the start (`ring.S`). No AVX-512: the table for `cpuid` must not offer it. Where `cpuid` is not a fault it shows the real processor, and a libc takes AVX-512 only if XCR0 has it (memory).

## 5. Files
* **First, read only.** The rights say blocks, e.g. `r:2`. The adapter takes the first space in `RIGHTS` (0x801FF100) as a FAT32 volume; names are paths inside it (or inside one directory given as a word). `..` above it: ENOENT. Names are FAT short names, capitals: `open("a.txt")` finds `A.TXT`; long names are a later step. A program that distinguishes `a` and `A` will see a difference.
* **Reader.** There is one in Lean: `nano/dir.lean`, `nano/path.lean` (what the trusted screen runs); the `fat` of `sys.lean` only finds a name in the first directory. For the first version a short C reader: safety does not hang on it. Later run nano's compiled one inside the process, as `files/process/` does.
* **Writing later:** `files/nano/change.lean` gives the write orders and has the crash proof (`FILES.md`). The adapter would keep a file in memory and call it at `close`: whole files only, at most 900000 bytes today.

## 6. The long way (all from memory: the project pages did not resolve from here)
| step | gives | needs |
|---|---|---|
| A | command line tools | the table above |
| B | first picture, **cheapest graphical program: a C program that draws into a buffer and shows it** | a "show this rectangle" request or a screen right; keyboard request. Nothing of Linux |
| C | dynamic programs | ELF interpreter, file `mmap`, many files |
| D | threads | `clone`, `futex`, a scheduler in the kernel or in the adapter; changes "one process runs" |
| E | Wayland clients and server | unix sockets that pass descriptors, shared memory, `epoll`, `timerfd` |
| F | **wlroots** with its pixman renderer, headless | E. Then a backend of our own: an output whose `commit` copies the buffer to the framebuffer, and input devices from the keyboard request. Replaces DRM/KMS, libinput, udev |
| G | **foot** (draws in software), then **Sway** | F, D, fonts; several processes |
| H | **Thunar** | GTK 3, D-Bus for parts, writing files; software drawing is enough |
| I | **Ghostty** | GTK 4 and OpenGL: a software GL (Mesa llvmpipe, which compiles code at run time: writable and executable memory, threads) |

The screen today belongs to the trusted screen and the firmware; giving pixels to a program is its own decision and has its own safety question (a program can then draw a false prompt).

## 7. Who did it before
Licence checked by reading the file: gVisor, Unikraft, OSv (web), musl (`/usr/share/doc/musl/copyright`), rattle and doppio (`LICENSE`). All other licences are memory; their hosts did not resolve.

| | licence | may come here | lesson |
|---|---|---|---|
| gVisor | Apache-2.0 (some files MIT, BSD) | no | Linux's interface in a separate, unprivileged program: shape (b). It is large; compatibility is years of tests |
| Fuchsia Starnix | BSD-style (memory) | if so, yes | a fault of the child goes to a program that answers |
| FreeBSD Linuxulator | BSD-2-Clause (memory) | yes | in the kernel: a table of calls, one by one |
| WSL 1 | closed | no | translation had gaps and slow files; WSL 2 runs real Linux (memory) |
| Unikraft | BSD-3-Clause | yes | shape (a); a table of calls as functions, and rewriting or trapping `syscall` |
| OSv | BSD-3-Clause | yes | one address space, calls are function calls: our step 0 |
| Genode | AGPL-3.0 with exception (memory) | no | its libc turns POSIX into its own requests |
| seL4 CAmkES, libsel4 libraries | BSD-2-Clause (memory) | yes | musl with system calls pointed at a function: our step 0 |
| musl | MIT | yes | all calls go through one header per processor |
| Linux `nolibc` | LGPL-2.1 OR MIT (memory) | under MIT | small start code and calls, good for test programs |

Linux itself has the shape of K1: `PR_SET_SYSCALL_USER_DISPATCH`, made for Wine (memory).
**As a reference:** `anthropics/rattle`, `x86-model/x86-user/lean/X86User/` (Apache-2.0: read and compare, copy nothing). `Linux/Kernel.lean` line 39 answers an unknown number with ENOSYS; `Abi/Sysno.lean` has the numbers; `x86-run` runs binaries on it (not run here).

## 8. The table and the experiment
* `try/table.h`, `try/table.c`: `long answer(long number, long a, long b, long c, long d, long e, long f)`, no C library (`nm -u` shows only the `host_` functions). Files: a list in memory, then a FAT32 volume in blocks (short names, read only). `try/host_box.c`: the host functions with LeanBox's requests; compiles, **not run there**.
* `try/adapter.c`: the loader for plain Linux. A seccomp filter turns each `syscall` below 4 GiB into SIGSYS, and the table answers. `strace` shows the program's calls only as SIGSYS; what reaches Linux after the filter is `write`, `arch_prctl`, `exit_group` and the return from the signal.
* `try/test.sh` (`apt-get install busybox-static musl-tools mtools dosfstools`): 75 runs of busybox `echo cat wc sort grep` and of a musl and a glibc cat give the same output, messages and status as on Linux; planted: an unknown call, a file that is not there, writing, no disk, a right that does not cover the volume (EACCES, image unchanged).
* `doppio` behind the same table (by hand, `adapter -f in DOPPIO in`): `verdict 1`, status 1, as on Linux. It asks for 21 GB of address space twice, so not in 44 MiB.
* **What it does not show:** anything about LeanBox: no page tables, no real blocks. `mprotect` is a pretence; `getrandom` on Linux gives fixed bytes; `mmap` gives nothing back; a bad pointer of the program crashes table and program together.

## 9. A third way: an emulator in the box (no kernel change; not built)
**Dropped by the owner's decision, as too slow** (passed on by the coordinator; nothing was timed).
An x86-64 interpreter as an untrusted program in the box: 0x400000, FS base, `syscall`, `cpuid` and `rdtsc` are then its own data, and `table.c` answers.
* **Measured** (single-stepping `busybox echo hello`, `cat in`, `wc in` with `ptrace`, then `objdump`): about 400,000 instructions per run; together 9364 addresses and 137 mnemonics. This processor made glibc take AVX-512 paths; an interpreter that answers `cpuid` for a plain x86-64 should not see them (not checked).
* **An interpreter of our own** for that set: my guess is 800–1200 lines of C. Time per command: not measured.
* **`jart/blink`:** licence ISC (its `LICENSE`, commit 5d4016b), which GPL-2.0 allows. Size, memory need and the calls it makes to its host: not examined. Auto mode blocked the step that would have looked at its build options.
