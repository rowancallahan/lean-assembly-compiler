# A POSIX-like system in Lean: short guide

LB = LeanBox. Sources, and which claims are only from memory, are in DETAILS.md.

## What you have to decide (most important first; with my recommendation)
1. **Source compatibility or own system?** Run unchanged POSIX programs, or programs written for LB with a POSIX library on top. Recommendation: own small kernel interface; POSIX is a library, unproved at first.
2. **What is a right?** Disk block lists (today) or handles to files and other objects. Recommendation: handles to objects, given at start and passable to children only as a subset.
3. **One process at a time, or several?** Recommendation: one in the first specification; write `serve` so that a scheduler can be added (theorems "for every order").
4. **How processes start.** Recommendation: `spawn(code, args, handles)`; no `fork`, no asynchronous signals.
5. **Where files live.** In the proved kernel, or in a program that holds the block rights. Recommendation: a program; the kernel keeps blocks and rights.
6. **What survives a power cut.** Recommendation: state one theorem now: after a cut, a file has its old or its new content; a flush answer means it is on the disk, assuming the disk.
7. **Byte streams.** Recommendation: three descriptors from the start (input, output, messages), `read` with end of file and error, counts returned.
8. **Errors and exit status.** Recommendation: negative POSIX errno for requests; exit status 0..255 plus a separate "stopped, why".
9. **Text.** Recommendation: bytes everywhere, C locale only, UTF-8 passed through; file names are bytes without `/` and NUL.
10. **Time.** Recommendation: a right of its own; one 64-bit UTC value given at start; no time zones.
11. **What is secret from whom in time.** Recommendation: promise nothing about timing, and say so in the specification.
12. **Randomness.** Recommendation: a right of its own; bytes from the processor or a seed, named as an assumption.
13. **Users.** Recommendation: none in the kernel; a "user" is a set of rights chosen at login.
14. **Process 1 and services.** Recommendation: a fixed list, started in order, restarted with a limit; no dependency language.
15. **Versions.** Recommendation: a version number in the start record and in the disk format; unknown request gives ENOSYS; numbers are never reused.

## 1. Time
* Two clocks matter: the date (seconds since 1970 UTC; can be set, can jump back) and a monotonic one (only for durations).
* Traps: using the date for timeouts; days count as 86400 s although leap seconds exist; 32-bit time ends in 2038; time zone rules change several times a year.
* For proofs time is an input. For secrecy a fine clock is a leak; LB gives programs no clock request, but timer interrupts are still visible.
* Smallest promise: "a program with the right gets one time value at start; equal values and inputs give equal answers."
* Decide: may programs read time at all; store it as signed 64-bit UTC.

## 2. Processes
* A running program with an id and a parent; the parent collects its exit code with `wait`.
* Traps: unwaited children stay (zombies); ids are reused; descriptors are inherited by accident; signals interrupt anywhere; Ctrl-C hits a whole group; `fork` with threads breaks.
* LB today: rights only at start, child within parent, one process runs at a time.
* Smallest promise: "`spawn` runs the child only within the caller's rights and returns its exit code or why it was stopped."
* Decide: no `fork`, no signals; whether two processes can ever run at once (changes every theorem).

## 3. Files
* Names in directories lead to byte arrays; a program holds them through small numbers (descriptors).
* Traps: data is not on disk until `fsync` (and the directory too); check-then-open races; `..` after a symlink; names may be any bytes but `/` and NUL; shared `/tmp`.
* Programs expect `/dev/null`, `/dev/tty`, `/tmp`; replacing a file by `rename` is atomic between programs.
* Smallest promise: "after a power cut a replaced file holds the old bytes or the new; if the call said ok, the new."
* Decide: directory handles instead of paths; file system in kernel or program; no symlinks.

## 4. Streams
* Pipes and terminals: bytes in order, no position.
* Traps: reads and writes may be short; 0 from `read` means end, and never comes while some write end stays open; output is buffered when not a terminal and lost on a kill; a missing reader sends SIGPIPE.
* LB today: one output, input lies in memory at start.
* Smallest promise: "the reader gets a prefix of what the writer wrote, in order."
* Decide: pass whole outputs first (with a hard size limit) behind the same `read`/`write`; real pipes later.

## 5. Language and versions
* Locale changes sorting, character classes and number format. Use only the C locale; UTF-8 passes through as bytes.
* Traps: `\r\n` from Windows; a last line without newline; invalid UTF-8; `/bin/sh` is not bash; C23 differs from the C17 that POSIX 2024 names.
* Smallest promise: "text operations depend on the bytes only"; "a request number never changes meaning; unknown ones change nothing and fail."
* Decide: put a version in the start record, disk format and program files; unknown version is refused. Do not claim POSIX conformance.

## 6. Starting and services
* Process 1 starts everything, collects orphans, never exits, shuts down (stop, flush, power off).
* Traps: "started" is not "ready"; needing a service is not the same as starting after it; restart loops; stale PID files; logs fill the disk; devices appear in random order.
* From systemd do not copy: one large trusted process, dependency language, many unit types.
* Smallest promise: "the listed programs are started in order, each with exactly its listed rights, at most n restarts."
* Decide: fixed list, ordinary program (not in the kernel).

## 7. Users and rights
* Unix asks who you are (user, group, root); LB asks what you were given.
* Traps in Unix: a program can do everything its user can; setuid programs inherit the caller's environment; permission is checked only at `open`.
* LB gaps: block ranges do not name files; printing is not a right.
* Smallest promise (LB's `Claim`, for objects instead of blocks): changes only what it may write, learns only what it may read, children get no more.
* Decide: no users or setuid; which objects rights name.

## 8. Small things
* Programs expect: random bytes, `PATH HOME TERM TZ LANG`, some `/etc` files, `uname`.
* Traps: randomness repeats early at boot and in cloned machines; the caller controls the environment; build scripts fail on an unknown system name.
* Smallest promise: "a program learns only its start record (arguments, environment, handles, maybe time and seed) and the answers to its requests."
* Decide: source of randomness; network out of the first specification.

## 9. Utilities (155 in POSIX; full table in DETAILS.md)
* 56 only read input and write output: filters first (`cat head wc sort grep sed`), then `awk diff`, compilers last.
* 46 need files: look (`ls find`), then change (`mkdir rm cp mv`).
* 53 need the system: `sh` first, then processes, names and time, terminal, services.
* Decide: first specification = filters, basic file tools, a small `sh`.
