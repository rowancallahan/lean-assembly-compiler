# What LeanBox needs from XSH, at the least

XSH = the system interfaces of POSIX. This is a list of the smallest set the tools of TOOLS.md would call. The choice is a
judgment (**M**); the interfaces' pages were not read (only `_Exit`, `fork`, and the error entries of XSH 2.3, 2024). "Have" means: something does the job, **not** that it has the
POSIX form. No LeanBox interface has the POSIX form today: no file descriptors, no paths in the system, no errno.

Sources: requests of the x86 sandbox (keep_round1_sandbox `guest/README.md:20`, `sandbox/sys.lean:201-220`); plan of the
restricted box (keep_round1_restricted `PLAN_BOX.md` §3); file library (keep_round1_files `spec/Files.lean`, a program over
disk blocks); design `REQUESTS.md` (keep_round1_tools, not built).

| for | XSH | LeanBox x86 today | lack |
|---|---|---|---|
| end | `_exit` | request 0, low byte: as POSIX | - |
| output | `write` to fd 1 | request 3: at most 4096 bytes, answer 0/1 not a count | count, fd |
| messages | `write` to fd 2 | none: one output only | a second stream; every tool's diagnostics need it |
| input | `read` from fd 0 | the typed words and input lie in memory at start | streaming, end of file, read errors |
| files by name | `open` `close` `read` `write` `lseek` | only blocks (requests 1, 2, 5); the file programs do FAT32 themselves | fd, paths, flags, errno, partial reads |
| file facts | `stat`/`fstat`/`lstat` | none (a reader gives names and sizes) | type, size, times; `test -f`, `ls -l`, `find`, `cp` |
| directories | `opendir` `readdir` `closedir` `mkdir` `rmdir` | library: mkdir, rmdir; lists as text | the calls |
| remove, rename | `unlink` `rename` | library: delete, rename in the same directory | across directories |
| links, modes, owners | `link` `symlink` `readlink` `chmod` `chown` `umask` `utime` | none (FAT has no such things) | all; `ln chmod chown touch` cannot be POSIX on FAT |
| safe writing | `fsync` | request 5 (flush of the whole disk) | per file |
| processes | `posix_spawn` or `fork`+`exec`, `waitpid` | request 4: start code, wait, status 0..255 or 256 | by name, arguments as argv, environment |
| pipes | `pipe` `dup2` | the shell of the trusted screen passes whole outputs | in LeanBox x86 none |
| signals | `kill` `sigaction` | only Ctrl-C and a time limit, which end the program | all |
| where am I | `chdir` `getcwd` | none; paths are whole | `cd`, `pwd` |
| time | `clock_gettime`, `nanosleep` | none for programs (on purpose: no clock in ring 3) | `date sleep touch` |
| memory | (no XSH call needed) | fixed areas given at start | - |
| identity | `getuid` `uname` `isatty` | none | `id uname more` |

## Smallest useful step
For the tools that exist: **file descriptor 2** (diagnostics), a **read** that can fail and say so, and **errors as negative
errno** (ERRNO.md A3). For file tools: `open(read)`, `read`, `close`, `readdir`, `stat`. Writing, processes and signals after that.

## Restricted box plan
`exit` and `write(1, ..)` follow the Linux RISC-V numbers and negative errno. Block requests are not XSH calls and need not be.
It lacks `read` and any stream for messages.
