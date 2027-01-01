# 4. Streams

Marks: **[R: where]** / **[M]**. "2024" = POSIX.1-2024.

## What it is
A stream is bytes in order without a position: a pipe between two programs, a terminal, a network connection. Programs use the same `read` and `write` as for files.

## What programs rely on
* `read` returns 1..n bytes, or **0 = end of file**, or an error. From a pipe: 0 only when no writer has it open; else it waits. [R: 2024 `read`]
* A blocking `write` to a pipe normally writes all; writes up to `PIPE_BUF` bytes (at least 512) are not mixed with other writers'. [R: 2024 `write`; 512: M] Linux: 4096, and a pipe holds 65536 bytes by default. [R: pipe(7); 4096: M]
* Writing to a pipe with no reader: signal `SIGPIPE` (kills by default), else error `EPIPE`. This is how `yes | head -1` ends. [R: 2024 `write`; M]
* `stderr` is not fully buffered; `stdin`/`stdout` are fully buffered only if not a terminal. [R: 2024 XSH 2.5]

## Traps
* **Short reads and writes** are normal: always loop. [M; 2024 `read`]
* The same program behaves differently on a terminal and in a pipe: output appears late, and is **lost** if the program is killed with a full buffer. [R: 2024 XSH 2.5; M]
* Descriptors forgotten open: if any process still holds the write end, the reader never gets end of file. [R: 2024 `read`; M]
* Deadlock: a parent writes a large input to a child and then reads its output; both pipes fill. [M]
* A terminal is not a pipe: it edits lines, echoes, turns Ctrl-D into "read returns 0" once (the stream is not closed), Ctrl-C into a signal. [R: 2024 XBD 11; M]
* Programs must check errors of the final flush, or a full disk is silent. [M; seen in keep_round1_posix TOOLS.md for unreadable input]
* An ignored `SIGPIPE` is inherited by children, which then see `EPIPE` errors. [R: 2024 `exec`; M]

## LB today
One output (`print`, up to 4096 bytes, answers yes/no, no count). Input lies in memory at start. No second stream, no end-of-file, no pipes; the trusted shell passes whole outputs. [R: keep_round1_posix SYSTEM.md]

## Smallest version to promise
"`write(fd, bytes)` appends exactly the first k bytes to that stream and returns k; `read(fd, n)` returns the next at most n bytes of it, and 0 only at its end." Fds 0, 1, 2 given at start.
Then a theorem about pipes: "the bytes the reader gets are a prefix of the bytes the writer wrote, in order."

## Owner decides
* Pipes by passing whole outputs (pure, simple; fails for endless or huge streams) or real pipes (needs two runnable processes, topic 2). My view: first version whole outputs with a size limit that fails loudly; same `read`/`write` interface, so the change is later invisible.
* Writing with no reader: error return only, no signal (my view).

## Can wait
Non-blocking mode, `poll`/`select`, sockets, terminal modes (`termios`), job control.
