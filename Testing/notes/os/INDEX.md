# Notes on a POSIX-like system in Lean: what to know before writing its specification

Research and notes only. "LB" = LeanBox. "2024" = POSIX.1-2024. Each claim is marked **read** (where) or **memory** ([M]).
"My view" = a judgment. Each topic: what it is, what programs rely on, traps, smallest promise, decisions, what can wait.

| file | topic |
|---|---|
| 01-time.md | clocks, epoch, leap seconds, 2038, time zones, time as input and as leak |
| 02-processes.md | PIDs, fork/spawn, wait, signals, groups and terminal, limits |
| 03-files.md | descriptors, paths, links, permissions, rename, fsync, locks, /dev /proc /tmp |
| 04-streams.md | pipes, SIGPIPE, buffering, end of file, partial reads |
| 05-language-versions.md | locale, UTF-8, sort order, versions, feature tests, compatibility |
| 06-services.md | process 1, order, restart, logs, timers, shutdown, devices, logins |
| 07-users-rights.md | users, root, setuid, capabilities, against LB's rights |
| 08-small-things.md | randomness, names, environment, /etc |
| 09-utilities.md | all POSIX utilities by what they need, in order |

## What the owner has to decide, most important first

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
