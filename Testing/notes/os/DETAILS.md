# Details and sources (the owner need not read this; read GUIDE.md)

Marks: [R: where] read for these notes, [M] from memory, not checked. "2024" = POSIX.1-2024. "LB" = LeanBox. "My view" = a judgment. "INDEX n" = decision n in GUIDE.md.

## 1. Time

Marks: **[R: where]** read for this note, **[M]** from memory. "2024" = POSIX.1-2024. "LB" = LeanBox. "My view" = a judgment.

### What it is
The machine has counters that tick, and one battery clock (RTC) that survives power off. The system turns them into several "clocks": one says what date it is, others only measure how long something took.

### What programs rely on
* **Real time** (`CLOCK_REALTIME`): seconds and nanoseconds since 1970-01-01 00:00 UTC (the Epoch). It can be set, so it can jump, also backwards. [R: 2024 `clock_gettime`]
* **Monotonic** (`CLOCK_MONOTONIC`): from an unspecified start, never set, never backwards. Required since 2024. Timeouts must use it. [R: same]
* **Boot time** (`CLOCK_BOOTTIME`, Linux only): like monotonic, but also counts time asleep; monotonic does not. [R: systemd.timer(5); clock_gettime(2)]
* Relative sleeps do not change when the real clock is set; absolute deadlines on the real clock do. [R: 2024]
* File times, `make` (rebuild if the source is newer), logs, certificates, caches. [M]

### Traps
* Every day has exactly 86400 seconds in the Epoch count. Real UTC days sometimes have a leap second, so the count does not say how real seconds were spent; how the clock absorbs it is implementation-defined. [R: 2024 XBD 4.19] Linux can repeat or skip a second; TAI (no leaps) is a Linux-only clock. [R: clock_gettime(2), adjtimex(2)] Others smear it over a day. [M]
* Leap seconds: last one end of 2016, TAI-UTC = 37; the installed list expires 2027-06-28. [R: /usr/share/zoneinfo/leap-seconds.list, tzdata 2026f] Plan to stop adding them by 2035. [M]
* 2038: a signed 32-bit count ends at 2038-01-19 03:14:07 UTC. [R: clock_gettime(2); 2024 `time`] It hides in disk formats and protocols, not only in `time_t`. FAT stores local time in 2-second steps, years 1980-2107. [M]
* Time zones are politics. The rules are a data package (tzdata), changed several times a year. [M] A program reads `TZ`, else a system default. [R: 2024 XBD 8, TZ] Files are binary "TZif"; version 2 on has 64-bit times. [R: tzfile(5)]
* A local time can occur twice or not at all (summer time changes). [M] The sign in `TZ` is reversed: positive means west of Greenwich. [R: 2024 XBD 8]
* The RTC may hold UTC or local time (Windows habit), and may be wrong or empty. A calendar timer then fires at odd moments. [R: timedatectl(1), systemd.timer(5)]
* Who sets the clock: only privileged code [R: 2024, "appropriate privileges"]; normally a network time daemon (NTP), which slews (runs faster/slower) or steps. [M; systemd-timesyncd(8) is one]
* NTP without authentication lets the network choose your date. [M]

### Time as input of a proved program
A pure program gets time only as an argument. Then its theorems hold for every time, including a wrong or backwards one. A theorem that needs "time goes forward" must assume it of the monotonic clock only, and name that assumption.

### Time as a leak
LB takes the processor's clock away from programs (`rdtsc` faults). What is left: timer interrupts visible through segment registers, how long its own requests take, the 10 s limit. No theorem is about time. [R: keep_round1_sandbox SANDBOX.md "Time"] Giving programs a fine clock makes cache attacks much easier; a coarse date given once at start adds little. My view.

### Smallest promise for LB
1. "A program learns the time only if its rights say so, and then it is one number, fixed at start: two runs with the same number, inputs and allowed blocks give the same answers."
2. Later: "successive answers of the monotonic request never decrease."
Promise nothing about the date being right.

### Owner decides
* May programs read time at all; only at start or by request; how fine.
* Which clock the system's own 10 s limit uses (today: the processor's counter [R: SANDBOX.md]).
* Stored format: signed 64-bit seconds UTC plus nanoseconds (my view: yes, everywhere, from day one).

### Can wait
Time zones (print UTC), leap seconds (document: ignored), NTP, setting the clock, suspend, CPU-time clocks, sleep and timers.

## 2. Processes

Marks: **[R: where]** / **[M]** as in 01. "2024" = POSIX.1-2024.

### What it is
A process is a running program: memory, open files, an identity (PID), a parent. Processes form a tree; the system delivers events to them as signals.

### What programs rely on
* `fork` copies the caller; `exec` replaces the program, keeping PID, open descriptors and ignored signals; caught signals go back to default. [R: 2024 `fork`, `exec`] `posix_spawn` does both in one call. [R: 2024]
* Arguments and environment are two lists of byte strings with a shared size limit `ARG_MAX`. [R: 2024 `exec`] Linux: also 128 KiB per string. [R: execve(2)]
* The parent gets the child's end with `wait`: either an exit code (only the low 8 bits) or "killed by signal n". [R: 2024 `_Exit`, `wait`]
* Shell: 127 not found, 126 not executable, above 128 killed by a signal. [R: 2024 XCU 2.8.2]
* A new program has descriptors 0, 1, 2. If not, the standard says it may misbehave. [R: 2024 `exec`]

### Traps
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

### LB today
Rights are given only at start, and a child's are within the parent's. One process runs at a time: the parent waits. At most 4 deep. Answer: status 0..255, or 256 for "stopped". No PIDs, signals, environment, descriptors. [R: keep_round1_sandbox guest/README, sys.lean]

### Smallest version to promise
"`spawn(code, args, rights)` runs the child only if `rights` are within the caller's; it returns once, with the child's exit code or the reason it was stopped; after return nothing of the child is left but what it wrote."
No fork, no signals, no PIDs: then zombies, orphans, reuse and EINTR do not exist. My view: keep this as long as possible. `fork` does not fit "rights at start" and costs the most proof.

### Owner decides
* `spawn` only, or also `fork` (old programs, shells).
* Will there be two runnable processes at once (needed for streaming pipes, services). This brings a scheduler and "for every schedule" into all theorems.
* Stop requests: a flag the program may poll, or asynchronous signals (my view: never asynchronous).
* Is the environment a thing, or only arguments (my view: a list of strings passed at spawn).

### Can wait
Job control, sessions, terminals, priorities, limits beyond memory and time, threads.

## 3. Files

Marks: **[R: where]** read, **[M]** memory. "2024" = POSIX.1-2024.

### What it is
A file is a byte array with facts (size, owner, mode, times); a directory maps names to files. A program names a file by a path and then uses a small number, the descriptor.

### What programs rely on
* Descriptor → "open file description" (holds the position, flags) → file. Copies made by `fork`/`dup` share the position. [R: 2024 `fork`]
* A name is 1..NAME_MAX bytes, any byte but `/` and NUL; it need not be text. Only `A-Z a-z 0-9 . _ -` are portable. [R: 2024 XBD 3]
* Paths resolve component by component, from `/` or the current directory (or a directory descriptor: `openat`). [R: 2024 XBD 4.16]
* Hard link: a second name for the same file. Symbolic link: a file holding a path. Deleting a name keeps the data while somebody has it open. [R: 2024 `rename`; M]
* **`rename` replaces atomically**: the new name always shows the old file or the new one. The standard says this for other running threads, not for power cuts. [R: 2024 `rename`]
* `O_CREAT|O_EXCL` creates only if absent, atomically, and refuses a symlink. `O_APPEND` writes at the end. [R: 2024 `open`]
* Must exist: `/`, `/dev/null`, `/dev/tty`, `/dev/console`, `/tmp` (contents need not survive). [R: 2024 XBD 10]

### Traps
* **Power cuts**: a successful write is only in memory. `fsync` asks for the storage device; what that means is implementation-defined. [R: 2024 `fsync`] On Linux the new name needs an `fsync` of the directory too. [R: fsync(2)] A failed `fsync` may have dropped the data; retrying can falsely succeed. [M] Safe replace: write a new file, fsync it, rename, fsync the directory. [M]
* `..` after a symlink goes to the parent of the link's target, not back where you came from. `/..` is `/`. [R: path_resolution(7); M] Linux follows at most 40 links. [R: same]
* **Check then use** races: between `stat` and `open` the name can change. Use descriptors and `openat`, not paths twice. [M]
* **Temporary files**: predictable names in the shared `/tmp` let another user plant a link. Use `mkstemp`, never `tmpnam`. [M]
* Permissions: read/write/execute for owner, group, others; on a directory "x" means "may pass through". `umask` removes bits from every new file. [M; 2024 `umask`] Removing a file needs write on the **directory**. [R: 2024 `rename` for renaming]
* Locks (`fcntl`) are advisory. The classic ones belong to the process and vanish when **any** descriptor of the file is closed [M; 2024 `close`]; 2024 adds per-open-file (OFD) locks. [R: 2024 `fcntl`]
* Odd names: newline, space, a leading `-`, invalid UTF-8, terminal escape codes. Scripts that split on spaces break. [M]
* Disk full or I/O error can show up only at `close` or `fsync`. [M]
* `/proc` is not POSIX, but many programs expect `/proc/self/...`, and `ps`, `top` read it. [R: proc(5); M] `/dev/zero`, `/dev/urandom` likewise. [M]

### LB today
Only blocks: read, write, flush, with rights as block ranges. File programs do FAT32 themselves: names 8.3, no links, no modes. [R: keep_round1_sandbox guest/README; keep_round1_posix TOOLS.md]

### Smallest version to promise
1. "A handle reaches only its file; a write changes only that file's bytes."
2. "After a power cut each file replaced by `replace(name, bytes)` holds the old bytes or the new; if the call returned ok, the new." (Assumes a disk that keeps what it confirmed.)
No links, no modes, no locks, no in-place rename across directories.

### Owner decides
* Paths from a global root, or only relative to a directory handle (my view: only handles: no `..`, no root, rights are visible).
* File system in the kernel or in a program (INDEX 5). Which disk format.
* Symlinks at all (my view: no). Timestamps at all (they need time, topic 1).

### Can wait
Hard links, sparse files, locks, mmap, extended attributes, `/proc`, quotas, several mounted file systems.

## 4. Streams

Marks: **[R: where]** / **[M]**. "2024" = POSIX.1-2024.

### What it is
A stream is bytes in order without a position: a pipe between two programs, a terminal, a network connection. Programs use the same `read` and `write` as for files.

### What programs rely on
* `read` returns 1..n bytes, or **0 = end of file**, or an error. From a pipe: 0 only when no writer has it open; else it waits. [R: 2024 `read`]
* A blocking `write` to a pipe normally writes all; writes up to `PIPE_BUF` bytes (at least 512) are not mixed with other writers'. [R: 2024 `write`; 512: M] Linux: 4096, and a pipe holds 65536 bytes by default. [R: pipe(7); 4096: M]
* Writing to a pipe with no reader: signal `SIGPIPE` (kills by default), else error `EPIPE`. This is how `yes | head -1` ends. [R: 2024 `write`; M]
* `stderr` is not fully buffered; `stdin`/`stdout` are fully buffered only if not a terminal. [R: 2024 XSH 2.5]

### Traps
* **Short reads and writes** are normal: always loop. [M; 2024 `read`]
* The same program behaves differently on a terminal and in a pipe: output appears late, and is **lost** if the program is killed with a full buffer. [R: 2024 XSH 2.5; M]
* Descriptors forgotten open: if any process still holds the write end, the reader never gets end of file. [R: 2024 `read`; M]
* Deadlock: a parent writes a large input to a child and then reads its output; both pipes fill. [M]
* A terminal is not a pipe: it edits lines, echoes, turns Ctrl-D into "read returns 0" once (the stream is not closed), Ctrl-C into a signal. [R: 2024 XBD 11; M]
* Programs must check errors of the final flush, or a full disk is silent. [M; seen in keep_round1_posix TOOLS.md for unreadable input]
* An ignored `SIGPIPE` is inherited by children, which then see `EPIPE` errors. [R: 2024 `exec`; M]

### LB today
One output (`print`, up to 4096 bytes, answers yes/no, no count). Input lies in memory at start. No second stream, no end-of-file, no pipes; the trusted shell passes whole outputs. [R: keep_round1_posix SYSTEM.md]

### Smallest version to promise
"`write(fd, bytes)` appends exactly the first k bytes to that stream and returns k; `read(fd, n)` returns the next at most n bytes of it, and 0 only at its end." Fds 0, 1, 2 given at start.
Then a theorem about pipes: "the bytes the reader gets are a prefix of the bytes the writer wrote, in order."

### Owner decides
* Pipes by passing whole outputs (pure, simple; fails for endless or huge streams) or real pipes (needs two runnable processes, topic 2). My view: first version whole outputs with a size limit that fails loudly; same `read`/`write` interface, so the change is later invisible.
* Writing with no reader: error return only, no signal (my view).

### Can wait
Non-blocking mode, `poll`/`select`, sockets, terminal modes (`termios`), job control.

## 5. Language and versions

Marks: **[R: where]** / **[M]**. "2024" = POSIX.1-2024.

### What it is
Locale settings change how programs treat text; version numbers say which rules hold. Both silently change what a program does.

### What programs rely on
* The **POSIX locale = C locale** must exist; it is what a C program has until it calls `setlocale`. The default of a system may be another. [R: 2024 XBD 7.2] Scripts set `LC_ALL=C` to get it. [M]
* Variables: `LC_ALL` beats each `LC_*`, which beats `LANG`. [M; 2024 XBD 8]
* A **line** ends with `\n` (one byte). A last piece without `\n` is not a line. A **text file** has no NUL and no line longer than `LINE_MAX`; many utilities are only defined on text files. [R: 2024 XBD 3]
* `sort` orders by the locale's rules, ties by byte order if the rules are not total. [R: 2024 `sort`]

### Traps
* In other locales, `[a-z]` may include capitals, sorting ignores case or punctuation, the decimal point may be a comma, dates are translated. [M]
* UTF-8: 1-4 bytes per character; bytes of `/`, NUL, `\n` never occur inside another character, so byte programs work. "Characters" (`wc -m`), case folding and column width need tables that change with each Unicode version. [M]
* Input may be invalid UTF-8; the same accented letter can be written two ways (normalisation). [M]
* Windows files end lines with `\r\n`; a script then fails with strange messages. [M]
* Versions: POSIX 2001 / 2008 (`200809L`) / 2024 (`202405L`). A C program asks with `_POSIX_C_SOURCE`; without it headers may show more names. [R: 2024 XSH 2.2; unistd.h]
* C: 2024's compiler utility is `c17` (ISO C17). [R: 2024 `c17`] C23 exists and changes meanings (e.g. `f()` means no arguments, `bool` is a keyword). [M]
* Shells: `/bin/sh` is POSIX shell (dash on Ubuntu), not bash; `[[ ]]`, arrays are bash only. [M] A script's first line `#!` names its interpreter (2024 leaves it unspecified). [M]
* Find out at run time: `uname`, `getconf`, `sysconf`, `_POSIX_VERSION`. [R: 2024 unistd.h] In practice build scripts test each feature by trying it. [M]
* Behaviour that programs see is a promise forever: Linux never changes a system call's meaning. [M]

### Smallest version to promise
"All text operations of the system are functions of the bytes alone: no locale." and "A request number keeps its meaning in all later versions; an unknown number changes nothing and returns ENOSYS." The second is a theorem about `serve` (today: unknown is refused [R: sys.lean]).

### Own versions to fix early
* nano: the language version and the Lean version a proof was made with; a program file should name the language version.
* LB requests: one version word given at start.
* Disk format: magic bytes plus version at the start; an unknown version is refused, never guessed.
* Program file format: the same, even if the first one is raw bytes (today raw, up to 1 MiB [R: guest/README]).

### Owner decides
* C locale only (my view: yes). Which POSIX edition to cite (my view: 2024). Whether to claim POSIX at all: conformance is certified and needs far more (my view: never claim it; say "follows page X").

### Can wait
Other locales, message translation, `localedef`, Unicode tables, C toolchain.

## 6. Starting and services

Marks: **[R: where]** / **[M]**.

### What it is
The kernel starts one program, process 1. It prepares the system, starts the long-running programs (services), and stops everything at the end.

### Process 1 must
* Start everything else; collect dead orphans (topic 2). [R: wait(2)]
* Never exit: on Linux the kernel panics. [M]
* On Linux it receives only signals it handles. [R: pid_namespaces(7)]
* Shut down: stop services, unmount, flush disks, power off. [R: bootup(7)]

### The family
* **sysvinit**: numbered shell scripts run in order per "runlevel"; daemons put themselves in the background and write a PID file. [M; daemon(7) lists the steps] **OpenRC**: scripts with declared dependencies. [M]
* **runit**: three stages (set up, run, shut down); one supervisor per service directory restarts `./run` when it ends, waiting 1 s if it ended at once. [R: runit(8), runsv(8)] **s6**: the same idea, smaller parts. [M]
* **systemd**: declarative unit files; `Wants`/`Requires` (pull in) are separate from `Before`/`After` (order); parallel start, so order is not deterministic. [R: systemd.unit(5), bootup(7)] Also timers, logging (journal), device events (udev), login sessions (logind). [R: systemd.timer(5), udev(7), logind(8)]

### Traps
* Requiring is not ordering: without `After` both start at once. [R: systemd.unit(5)]
* "Started" is not "ready": a forked process may not listen yet. systemd has notify types for this. [R: systemd.service(5) Type=]
* Restart loops need a rate limit. [R: systemd.service(5); M for the defaults]
* PID files go stale and point at strangers (PID reuse). Supervisors that stay the parent avoid this. [M]
* Logs: a pipe from each service to a logger; decide size limit, what happens when full (block, drop, overwrite). [R: journald.conf(5) has such limits; M]
* Timers: wall clock jumps; machine off at the due time (`Persistent=` runs it later). [R: systemd.timer(5)] cron has no catch-up and a nearly empty environment. [M]
* Shutdown: ask (TERM), wait a fixed time, kill, then sync and unmount. Order is the start order reversed. [M]
* Devices appear late and in changing order; names must come from properties, not from discovery order. [R: udev(7)]
* Login: check who it is, open a session on a terminal, set `HOME`, `PATH`, and rights; kill or keep its processes at logout. [M]

### Do not copy (my view)
Process 1 that does many jobs (parsing, logging, devices, network, DNS, time, logins in one body of trusted code); many unit types and implicit default dependencies; rules that run arbitrary programs on device events; behaviour depending on generated units and drop-in override files.

### Smallest useful subset
A fixed list of (program, rights, restart limit), known at build or boot time. Start in list order, restart on exit up to n times, each service's output to a bounded log, shutdown in reverse order.

### Smallest version to promise
"Each service runs with exactly the rights in the table, and is started at most n+1 times." Needs several processes (topic 2); with one process at a time it is only: "at boot the listed programs run in order, each with its listed rights."

### Owner decides
* Is process 1 part of the proved kernel or an ordinary program with all rights (my view: ordinary program, small, proved later).
* Fixed list or dependencies (my view: fixed).

### Can wait
Timers, cron, udev (fixed drivers found at start), logins, mounting more than one disk, socket activation.

## 7. Users and rights

Marks: **[R: where]** / **[M]**.

### What it is
Unix gives each process a user number and group numbers; each file has an owner, a group and mode bits; user 0 (root) passes all checks. LB instead gives a program a list of what it may touch.

### What programs rely on
* Real, effective and saved user and group ids; checks use the effective one. [R: credentials(7)]
* **setuid bit**: a program file that runs with its owner's id, not the caller's (`passwd`, `sudo`). [M]
* Linux splits root into "capabilities", per thread; `CAP_SYS_ADMIN` has become a catch-all. [R: capabilities(7); "catch-all": M]
* `id`, `chown`, `chmod`, and programs that check `getuid() == 0`. [M]

### Traps
* A setuid program inherits environment, descriptors, limits and working directory from an untrusted caller. Loaders ignore some variables for that reason. [R: 2024 XBD 8; M]
* Dropping privileges: groups first, then group id, then user id, and check that it worked. [M]
* **Ambient authority**: a program can do all its user can, also what the caller never meant (a "confused deputy"). [M]
* A permission is checked at `open`, not at each later read: changing the mode does not take away open descriptors. [M]
* Root in one place (file system, devices) is root everywhere. [M]

### LB today against this
| | Unix | LB |
|---|---|---|
| decides by | who you are | what you were given |
| given | at login, can change (setuid) | at start only, child's within parent's |
| object | files | disk block ranges, read and write apart |
| all-powerful | root | only the table of limits written on another computer [R: spec/Sandbox.lean] |
| revoke | partly | never needed: ends with the program |

The LB model is already a capability system, and its theorem is short (`Claim`). Users, setuid and modes would each enlarge it.

Gaps: block ranges do not name files (a file grows, moves); printing is not a right; there is no way to hand a program one new thing later, and no "start me something with more rights" (what `sudo` does).

### Smallest version to promise
Keep `Claim`: "a program changes only what it may write, learns only what it may read, and what it starts gets no more than it has." Extend "block" to "object".

### Owner decides
* Objects that rights name: blocks, files, directories (subtree), streams, clock, randomness (INDEX 2).
* May rights be passed between running processes (needs messages).
* How a person gets more rights: typed at the trusted prompt only (my view: yes, no setuid).
* What `id`, `getuid` answer to old programs (a fixed number).

### Can wait
Users, groups, passwords, capabilities in the Linux sense, access lists, revocation, audit logs.

## 8. Small things a first program asks for

Marks: **[R: where]** / **[M]**.

### What it is
Things no one designs but many programs assume: random numbers, environment variables, a few files under `/etc`, names of the machine and network.

### Randomness
* `getentropy` fills a buffer with unpredictable bytes (size-limited). [R: 2024] Linux `getrandom` may block until the generator is seeded. [R: getrandom(2)]
* Used for: hash tables against attacks, temporary names, keys. [M]
* Traps: early boot and virtual machine clones repeat values; `rand()` is not secret; processor instructions (`rdrand`) can fail and must be trusted. [M]
* For proofs: an input, like time. A theorem holds for every value; "unpredictable" is an assumption, never a theorem.

### Environment
* `PATH` where commands are searched (an empty entry means the current directory: a trap); `HOME`; `TZ`; `TERM` kind of terminal, looked up in a terminfo table; `LANG`/`LC_*`; `TMPDIR`; `USER`, `SHELL`, `PWD`. [M; 2024 XBD 8 lists them]
* It is inherited and can be set by the caller: never trust it in a program with more rights. [R: 2024 XBD 8]

### Files under /etc (not POSIX, but expected)
`passwd`, `group` (behind `getpwnam`), `hosts`, `resolv.conf`, `hostname`, `localtime`, `os-release`, `fstab`, `profile`, `shells`. [M; hier(7) for the layout] `/bin/sh`, `/usr/bin/env` as fixed paths in `#!` lines. [M]

### Names and network
* `uname` gives system, node name, release, version, machine. [R: 2024 `uname`; M] Build scripts branch on it: an unknown system name breaks many. [M]
* `gethostname`; names to addresses by `getaddrinfo`. [R: 2024 has these pages; M] Network byte order is big-endian. [M]
* A network is a large separate system (drivers, IP, TCP, DNS, TLS). Nothing in LB needs it yet.

### Also asked for
Memory (`malloc`, `mmap`), `isatty`, terminal size, `atexit`, `errno`, the current directory. [M]

### Smallest version to promise
"The start record holds: arguments, a list of environment strings, the handles, and (if granted) a time and a random seed. The program learns nothing else except by requests." This is one definition that the theorems can speak of.

### Owner decides
* Environment or not (topic 2). The `uname` answer (pick one name and keep it).
* Randomness: source, and whether it is a right (INDEX 12). Network: in or out of the first specification (my view: out).

### Can wait
`/etc` files, terminfo, hostnames, all networking.

## 9. Utilities

The 155 names of the POSIX.1-2024 utility index [R: via keep_round1_posix TOOLS.md, which has each one's state]. The grouping is a judgment from memory [M].

"Pure" here: reads its input and the files it is given, writes only to its output.

Order: A1, A2, B1, B2, C1 (with `sh`), C2, C3, C4, C5; A3 and B4 when somebody needs them.

### A. Pure: input and arguments to output (56)

| step | utilities |
|---|---|
| A1 first: filters and strings | true false echo printf test expr basename dirname cat head tail wc sort uniq cut tr paste join comm cmp grep sed od fold expand unexpand nl tsort cksum strings |
| A2 next: more text work | awk bc diff iconv dd pr asa gettext ngettext uuencode uudecode what |
| A3 last: compilers and formats (large, little system) | lex yacc m4 cflow cxref ctags xgettext msgfmt gencat nm strip compress uncompress zcat |

### B. Needs files (part 3) (46)

| step | utilities |
|---|---|
| B1 look | ls find du df file pathchk pwd readlink realpath more |
| B2 change | mkdir rmdir rm cp mv touch unlink tee split csplit patch pax ar |
| B3 links, modes, owners (only if LB has them) | ln link mkfifo chmod chown chgrp |
| B4 editors and large (part 4 for ed, ex, vi) | ed ex vi c17 make man localedef locale |
| B5 old version control (SCCS); do not build | admin delta get prs rmdel sact sccs unget val |

### C. Needs the system (53)

| step | utilities |
|---|---|
| C1 the shell and what lives inside it (parts 2, 4) | sh cd read getopts alias unalias command type hash umask ulimit wait jobs fg bg fc |
| C2 processes (part 2) | env xargs kill ps sleep time timeout nohup nice renice fuser |
| C3 names and time (parts 1, 8) | uname date cal getconf logname id who newgrp |
| C4 terminal (parts 2, 4) | tty stty tput tabs mesg write talk |
| C5 services (part 6) | at batch crontab logger |
| C6 inter-process memory, mail, printer, network; do not build | ipcrm ipcs mailx lp uucp uustat uux |

### Traps
* `cal` needs the date only without operands; `pr` prints a date in its header; `sort -o`, `uniq in out`, `sed w` write files; `awk` can start programs and open files. "Pure" holds for the rest of their use.
* Shell built-ins (`cd`, `umask`, `ulimit`, `read`, `jobs`) change the shell itself and cannot be separate programs.

### Smallest version to promise
"A pure tool's output and exit status are a function of its arguments and input." (The tools compiled by nano can carry this.)

### Owner decides
* Which groups are in the first specification (my view: A1, B1, B2, and a small `sh`).
