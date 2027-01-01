# 2. Processes

Marks: **[R: where]** / **[M]** as in 01. "2024" = POSIX.1-2024.

## What it is
A process is a running program: memory, open files, an identity (PID), a parent. Processes form a tree; the system delivers events to them as signals.

## What programs rely on
* `fork` copies the caller; `exec` replaces the program, keeping PID, open descriptors and ignored signals; caught signals go back to default. [R: 2024 `fork`, `exec`] `posix_spawn` does both in one call. [R: 2024]
* Arguments and environment are two lists of byte strings with a shared size limit `ARG_MAX`. [R: 2024 `exec`] Linux: also 128 KiB per string. [R: execve(2)]
* The parent gets the child's end with `wait`: either an exit code (only the low 8 bits) or "killed by signal n". [R: 2024 `_Exit`, `wait`]
* Shell: 127 not found, 126 not executable, above 128 killed by a signal. [R: 2024 XCU 2.8.2]
* A new program has descriptors 0, 1, 2. If not, the standard says it may misbehave. [R: 2024 `exec`]

## Traps
* **Zombie**: an ended process stays as a record until its parent waits. A parent that never waits fills the table. [R: 2024 `_Exit`, XBD 3]
* **Orphan**: children of a dead parent are handed to a system process (on Linux process 1 or a "subreaper"), which must wait for them. Killing a parent does not kill children. [R: 2024 `_Exit`; wait(2)]
* **PID reuse**: free after the wait, then usable again; `kill(pid)` can hit a stranger. [R: 2024 XBD 4.17; M] Linux offers a handle instead (`pidfd`). [R: pidfd_open(2)]
* `fork` in a program with threads copies one thread; locks held by others stay locked; only a few functions are safe until `exec`. [R: 2024 `fork`] `fork` also copies unflushed output buffers, so text appears twice. [M]
* Descriptors are inherited unless marked close-on-exec: a child gets access nobody meant to give. [R: 2024 `exec`]
* **Signals** arrive at any instruction. Handlers may call only "async-signal-safe" functions. [R: 2024 XSH 2.4] Two of the same kind pending count once. [R: signal(7)] Blocked calls may fail with `EINTR`. [R: 2024] `SIGKILL`, `SIGSTOP` cannot be caught or ignored. [R: 2024]
* Signals a program meets: INT (Ctrl-C), QUIT, TERM (please end), KILL, HUP (terminal gone), PIPE (reader gone), CHLD, SEGV/BUS/ILL/FPE (faults), ALRM, TSTP/CONT/TTIN/TTOU (job control). [R: 2024 signal.h]
* **Groups, sessions, terminal**: a pipeline is a process group; a session has one controlling terminal with one foreground group. Ctrl-C sends INT to the whole foreground group, not to one process; a background reader is stopped (TTIN). [R: 2024 XBD 11] Daemons use `setsid` to get no terminal. [M]
* The shell starts `&` commands with INT and QUIT ignored, and children inherit that. [R: 2024 XCU 2.12]
* Process 1 on Linux gets only signals it has a handler for. [R: pid_namespaces(7), said of a namespace's init]
* **Limits**: soft and hard, per process, inherited: CPU seconds, file size, open files, stack, memory. [R: 2024 `getrlimit`]

## LB today
Rights are given only at start, and a child's are within the parent's. One process runs at a time: the parent waits. At most 4 deep. Answer: status 0..255, or 256 for "stopped". No PIDs, signals, environment, descriptors. [R: keep_round1_sandbox guest/README, sys.lean]

## Smallest version to promise
"`spawn(code, args, rights)` runs the child only if `rights` are within the caller's; it returns once, with the child's exit code or the reason it was stopped; after return nothing of the child is left but what it wrote."
No fork, no signals, no PIDs: then zombies, orphans, reuse and EINTR do not exist. My view: keep this as long as possible. `fork` does not fit "rights at start" and costs the most proof.

## Owner decides
* `spawn` only, or also `fork` (old programs, shells).
* Will there be two runnable processes at once (needed for streaming pipes, services). This brings a scheduler and "for every schedule" into all theorems.
* Stop requests: a flag the program may poll, or asynchronous signals (my view: never asynchronous).
* Is the environment a thing, or only arguments (my view: a list of strings passed at spawn).

## Can wait
Job control, sessions, terminals, priorities, limits beyond memory and time, threads.
