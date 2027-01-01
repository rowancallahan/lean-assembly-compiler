<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Python in the box: a study. Nothing in LeanBox.
Measured on Linux (x86-64, musl). "With our library": the interpreter's objects linked with `libc/`'s musl and `table.c`, as a Linux program that reads files from a FAT32 image (`net/linux.c`). The objects were compiled against this Linux's musl headers. No script of the study is kept as a test.

## CPython 3.15.3, unchanged C, static
Off: sockets, select, threads (none can start), subprocess, ctypes, dlopen, mmap, ssl, zlib, bz2, lzma, sqlite, readline, curses. `./configure --without-mimalloc --disable-shared`: **mimalloc reads the thread register, which the box does not set.** `-D_Thread_local=`.
| | |
|---|---|
| program, stripped, with our library | 7.0 MB (7.5 MB with `encodings` frozen in) |
| memory (native; VmData / peak), `print(sum(range(100)))` | 4.6 / 10.7 MB; with `json`, `re` and a file 6.2 / 12.2 MB. Writable data of the program about 1 MB |
| time to run the small script, Linux | 9 ms (frozen). In QEMU and in the box: not measured |
| calls (`strace`, native) | memory, files (`open read lseek stat fstat getdents64 readlink getcwd`), `getrandom`, signals, `fcntl ioctl sysinfo prlimit64 gettid`. No unknown call was reported by our library |
| files before the first line | `encodings/` (`__init__`, `aliases`, `utf_8`). With them frozen: none; it then warns that it finds no standard library |
| standard library | 16 MB of `.py` without tests and GUI; read from the volume, which worked. Freezing is CPython's own mechanism (`Tools/build/freeze_modules.py`); tried with `encodings` only |

**A bug of our library found by it:** musl asks for the stack's size with `mremap`, and `table.c` always said `ENOMEM`: it asked for ever. Fixed (in the box too).

## MicroPython 1.30.0 (MIT), unix port, static
| variant | with our library | |
|---|---|---|
| minimal | 268 KB | no `json` or `re` |
| standard | **607 KB** | ran the same script: `json`, `re`, reading a file; a new file: "Read-only file system" |
Both fit the box's 1 MiB today, without files, if the script comes as input or from the volume. Not tried in the box.

## NumPy (BSD-3-Clause): later; not looked at.

## What LeanBox would have to change for CPython
| | today | needed |
|---|---|---|
| program size | 1 MiB | 8 MiB |
| memory | 43 MiB, of which the library gives 16 by `mmap` | enough for small scripts |
| time | 10 s for a command | not known: measure in the box first. A 7 MB program must also be read from disk |
| files open at once | 32 | enough for the scripts tried |
| folders | read | read is enough to import; **making, writing, renaming and deleting files do not exist** (only `/wN`) |

## Licences
CPython: PSF-2.0 (with expat, libmpdec, HACL: MIT or BSD kind). MicroPython: MIT. Our library files are `Apache-2.0 OR GPL-2.0-only`: linked with them they are taken under Apache-2.0, which fits PSF, BSD and MIT. musl MIT, lwIP BSD-3-Clause.
