# Every error and status number, against POSIX names

Review only; no code changed. Text: **POSIX.1-2024** (Issue 8, pubs.opengroup.org): `<errno.h>`, XCU 2.8, `_Exit`, `fork`,
`kill`, and the utility pages. It was first written from the 2017 pages (`manpages-posix` 2017a) and then re-checked.
Marks: **R** = read in 2024, **R17** = read only in the 2017 pages, **M** = from memory, not checked.

Branches: `here` = keep_round1_posix, else `keep_round1_<name>`. Line numbers as of 2027-01-01.

## 0. Rules
* **R** `<errno.h>`: POSIX fixes the names; each is a distinct positive int (EAGAIN/EWOULDBLOCK and ENOTSUP/EOPNOTSUPP may be equal). It fixes no numbers.
* Numbers below are Linux's. **M** Same on FreeBSD and macOS: EPERM 1, ENOENT 2, EIO 5, E2BIG 7, ENOEXEC 8, ENOMEM 12,
  EACCES 13, EFAULT 14, EEXIST 17, EXDEV 18, ENOTDIR 20, EISDIR 21, EINVAL 22, EFBIG 27, ENOSPC 28, EROFS 30, ERANGE 34.
  **Not the same:** EAGAIN (Linux 11, BSD/macOS 35), ENAMETOOLONG (36/63), ENOSYS (38/78), ENOTEMPTY (39/66),
  EOVERFLOW (75/84), ENOTSUP (95/45 macOS; FreeBSD 45).
* **R** Exit status of a process is not errno: only the low 8 bits reach `wait` (`exit()`). They are the second list (part B).

# A. Error numbers (errno kind)

## A1. Compiled programs (status register)
| where | value | meaning today | POSIX name, number | note |
|---|---|---|---|---|
| here `Spec/Alloc.lean:57` `oomFlag`; used :91, :142 | 2^64-1 (-1) | work memory too small | **ENOMEM** -12 | -1 read as errno is EPERM: wrong today |
| here `Nano/Main/CleanStop.lean:11` `capStatus` | -2 | a buffer/list is at its capacity (ARM only now, `Nano/Codegen/GenArm.lean:2`) | **ENOMEM** -12 | -2 is ENOENT. If -1 and -2 both become -12, callers and the two theorems `nano_stop_memory`/`_capacity` no longer tell them apart. To keep them apart: ENOBUFS (105 Linux) is the other name; POSIX describes it for socket operations (**R**, XSH 2.3) |
| here `Nano/Main/CleanStop.lean:13` `roomStatus`; `Nano/Run/GenMain.lean:73`, `HostOom.lean:128`, `Nano/Main/TopOn.lean:190,260` (`ofInt (-3)`) | -3 | output longer than the output block | **ERANGE** -34 ("Result too large", **R**) | -3 is ESRCH |
| here `Nano/Main/CleanStop.lean:34` | 0 / 1 | success / success with **empty output** | none: not an error | 1 read as errno or exit status says "failed". A caller must treat 0 and 1 alike |

Same constants on keep_round1_tools and keep_round1_restricted (`Spec/Alloc.lean:57`, `CleanStop.lean:11,13`).
Being changed to -12 / -34 by another session; not seen on any branch fetched here.

## A2. Plan for the restricted box (restricted `Testing/restricted/PLAN_BOX.md` §3, no code)
| value | meaning | POSIX | verdict |
|---|---|---|---|
| -1 | block not in the rights | EPERM | name exists. EACCES ("Permission denied") fits a missing right better; EPERM is for a missing privilege (**M**, judgment) |
| -14 | buffer not wholly in the window | EFAULT | fits |
| -22 | bad argument, block beyond the disk | EINVAL | fits |
| -5 | device error | EIO | fits |
| -38 | unknown request number | ENOSYS | fits; 38 is Linux only |

Open there: `write` with length > 512 or fd != 1 (use EINVAL, EBADF). Request numbers 93 `exit`, 64 `write` are Linux's for RISC-V; POSIX fixes none.

## A3. LeanBox requests today (x86, sandbox branch): answer in rax is 0, 1 or 2
Defined: `guest/guest.h:11`, `sandbox/sys.lean:193-196`, `guest/README.md:20`. **No errno at all.** 1 read as -1/EPERM would be right only by accident.

| answer | cases (`sandbox/sys.lean`) | POSIX name that fits |
|---|---|---|
| 0 | done | 0 |
| 1 refused | read/write block not in the rights (:207-212) | EACCES (13) |
| 1 | buffer not in the process's own memory (:207-229) | EFAULT (14) |
| 1 | print longer than 4096 (:213-215) | EINVAL (22) |
| 1 | start: a fifth process (`i < 3`, :216-218, :222-229) | EAGAIN (11) (**R** `fork`: process limit) |
| 1 | start: more rights than one's own (:222-229) | EPERM (1) |
| 1 | start: code over 0x1FF000, input over 1 MiB, over 8 spaces (:222-229) | E2BIG (7) |
| 1 | flush without any write right (:219) | EACCES |
| 1 | unknown request number (:220) | ENOSYS (38) |
| 2 disk | the disk reports an error, or cannot flush (:195-196, :210-212, :219) | EIO (5); "cannot flush" could be ENOTSUP |

To keep the theorems' shape, one number per line above has to be chosen in `asks`/`child`, which today join the reasons with `&&`.

| other number | meaning | POSIX |
|---|---|---|
| start's second answer in rdx: 0..255 / 256 (:197-200, :240-242) | child's exit status / it was stopped | not errno. 256 is outside the exit status range; a shell would show 128+signal |
| `finish`: low byte of rdi (:206) | exit status | matches **R** `exit()` |

## A4. LeanBox messages of the system itself (no number; sandbox `sandbox/texts.py:7-11`, printed from `sys.lean`)
| message (short) | `sys.lean` | nearest name |
|---|---|---|
| no such file | :141-148 `bad x 4` | ENOENT |
| file too long for a program | :144 | EFBIG (E2BIG for `exec` is about arguments) |
| file is empty | :143 | ENOEXEC |
| bad program name | :105 | EINVAL; too long: ENAMETOOLONG |
| a typed right is wrong | :111, :117 | EINVAL (a usage error: exit 2) |
| more rights than the disk's limits | :181 | EPERM |
| `w:` not whole sectors | `grant`, :178-181 | EINVAL |
| no good table of limits | `limits`, :265-270 | EINVAL / EIO |
| disk did not confirm the flush | `settled`, :57 | EIO |
| `STOP: the disk does not answer` (`sandbox/base.lean:182-190`) | | EIO |
| stopped: time is over / Ctrl-C / read / wrote / jumped / forbidden instruction / no such instruction / division / other (`why`, :231-246) | | not errno: signals. SIGXCPU or SIGALRM / SIGINT / SIGSEGV x3 / SIGILL or SIGSEGV / SIGILL / SIGFPE / none |

## A5. The file-changing programs (files `spec/Files.lean:92-98`, texts `files/Change.lean:204-210`, numbers in `files/process/rounds.lean:24`)
All end with exit status 1 (`files/process/run.S:306-316`); the numbers below never leave the program.

| no. | reason | POSIX name | no name fits because |
|---|---|---|---|
| 1 damaged | disk not sound | EIO | POSIX has no "file system damaged" |
| 2 twice | name twice in its directory | EIO | same |
| 3 illegal | no such entry / is a directory / not empty / exists / name not allowed | ENOENT, ENOTDIR, EISDIR, ENOTEMPTY, EEXIST, EINVAL | **one reason for six errors: cannot be mapped without splitting `Reason`** |
| 4 full | no free clusters | ENOSPC | |
| 5 crowded | directory cannot grow | ENOSPC | |
| 6 tooLong | file or disk beyond what the library does | EFBIG (file), EOVERFLOW or ENOTSUP (disk) | two causes in one |
| 7 | the program's output makes no sense | none | internal fault: should be a stop, not an error |
| 8 | too long | EFBIG | |
| 9 | the system answered r2 not 0 | from the answer: 1 EACCES, 2 EIO | |
| 10 missing | a name is missing | none (usage error) | exit status, not errno |
| 11 name | not a name | EINVAL, ENAMETOOLONG | |
| 12 elsewhere | `mv` to another directory | ENOTSUP | EXDEV is "Improper hard link" (**R**), not this |
| 13 many | too many words | none (usage) | |
| 14 long | more than 255 names in a path | ENAMETOOLONG | |
| 15 | disk cannot say that a block is written | ENOTSUP / EIO | |

## A6. The typed shell (gpl-os `spec/Shell.lean`, `spec/Operands.lean`)
No errno: refusals are text and status 2 (`Shell.lean:356-361`; part B). A file that is not there is a message, cause not split:
"not there, there twice, damaged or slow" (files `spec/Session.lean:99`) joins ENOENT, EIO and ETIMEDOUT-like cases in one.

# B. Exit statuses of tools and runners (not errno)

POSIX, **R**: XCU 2.8.2: command not found 127; found but not executable 126; ended by a signal: above 128, which signal
is shown in an implementation-defined way, and it may be above 255 (so 128+signal is custom, not required). `kill`: fixes signal numbers
1 HUP, 2 INT, 3 QUIT, 6 ABRT, 9 KILL, 14 ALRM, 15 TERM. Each utility fixes its own statuses (see TOOLS.md); mostly
0 / >0; `grep`, `cmp`, `diff`: 0 / 1 / >1.

| where | status | meaning today | remark |
|---|---|---|---|
| tools `cli_x86.c:80` (here: `cli_x86.c` end of `main`) | 0; `empty` header value; or the byte the tool gives | the tool's own | per tool in TOOLS.md |
| `cli_x86.c` `die` (tools :35, here :32; calls tools :51-85) | 2 | wrong tool name, cannot map, missing file, >255 args, input >1 MiB, cannot read, write failed | **wrong for some utilities**: `cat`, `wc`.. fail with 1 in GNU (POSIX: >0, so 2 is allowed); for `test` >1 means error (ok); a tool that defines 2 otherwise is confused |
| `cli_x86.c` tools :79, here :66 | 3 | the code stopped (memory, capacity, room) | allowed (>0, >1). The reason (-1/-2/-3) is only in the message `stopped, status N` |
| tools `sed2` (`unproved/sed2.lean`, README "sed") | 1, 4, 5 | script wrong; line 2^38 bytes; 2^40 steps | not built by default |
| tools `awk` | 2 | "no room" and refusals | POSIX awk: >0 |
| `nanorun.c:34` (here `Testing/nano/v2self/run/`) | 3 | trap in the interpreter | |
| `nanorun.c:40,54,76` | 2 | file or usage | |
| `nanorun.c:224` | 0 / 4 | done / compiler refused the text | |
| `nanorun.c:226` | 1 | the program gave status -1/-2/-3 | the three are lost (stderr only) |
| `shim/shim_{x86,rv,arm}.c:23-56` | 0, 1, 2, 3 | done, program stopped, setup, write failed | not a POSIX utility |
| `shim/shim_min_{rv,arm}.c:21-67` | 0, 1, 2, 3 | same, as raw `exit` | |
| here `Testing/programs/drivers/box.c:84-98` (UEFI, no OS) | 0..255, -1; `why` 1..9 | program's status; any failure | -1 is not a status POSIX can carry (low byte 255) |
| gpl-os shell `spec/Shell.lean:357-361` | 2 | line refused, too long, work limit, unknown tool, unknown variable | **on purpose**. POSIX shell: unknown command is 127, with a message; a script may go on or exit (**R**, 2.8.1, 2.8.2) |
| gpl-os `spec/Shell.lean:318` | 1 | file after `<` is not there | allowed (**R** 2.8.2 and `sh`: 1-125) |
| gpl-os `spec/Shell.lean:324` | 2 | disk was taken out | |
| gpl-os `spec/Operands.lean:35,99-100` | 2 (`no`, `big`) for every tool | refusals of the launcher: `-` name, >900000 bytes, >250 words | `cmp`/`grep`/`diff` >1 = error: ok. `test`: ok |

# C. What to change, cheapest first
1. Compiled status: -1 → -12, -3 → -34 (in progress). Decide -2: same -12 (loses the difference) or its own number.
2. Restricted box: nothing wrong; consider EACCES for a missing right. Write EBADF for `write` to another fd.
3. LeanBox x86: answers 1 and 2 → negative errno per the table in A3 (changes `sys.lean`, its proofs, `guest.h`).
4. Files library: split `illegal` (and `tooLong`) before any errno can be given.
5. Runners (`nanorun`, shims): pass the program's three stops on, or say they are not kept.
