# Ordinary C programs, with a C library, in the sandbox
A first trial, 2027-01-01. **Nothing here is proved or trusted:** the library and the table lie in the box with the program; a mistake here breaks the program, not the system.

    libc/build.sh DIR                       # musl 1.2.4 with musl.patch; echo, cat and wc of sbase, unchanged; hello.c
    libc/test.py OUT DIR                    # after sandbox/build.sh OUT ../nano: the same programs on Linux give the right answers; 10 s
    MUSL=DIR/musl GUEST=guest libc/leanbox-cc PROG prog.c      # any other program

* `musl.patch`, the whole change in musl: a request is a call of `lb_answer` instead of the instruction `syscall`; the thread pointer is a variable, since ring 3 cannot set FS; one file less.
* `table.c`, the answers to Linux's requests out of LeanBox's six: 20 numbers, files read only. Names: `/r0` is the text in the first space of `r:`, up to the first byte 0, and also standard input; `/block/N` is block N.
* `start.c`, `libc.ld`: from the first instruction to musl's start.

**Missing:** real file names, writing files, thread variables of a program's own (`_Thread_local`), threads, processes, time, more than 1 MiB of program or 16 MiB from `malloc`.
