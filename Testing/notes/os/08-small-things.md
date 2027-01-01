# 8. Small things a first program asks for

Marks: **[R: where]** / **[M]**.

## What it is
Things no one designs but many programs assume: random numbers, environment variables, a few files under `/etc`, names of the machine and network.

## Randomness
* `getentropy` fills a buffer with unpredictable bytes (size-limited). [R: 2024] Linux `getrandom` may block until the generator is seeded. [R: getrandom(2)]
* Used for: hash tables against attacks, temporary names, keys. [M]
* Traps: early boot and virtual machine clones repeat values; `rand()` is not secret; processor instructions (`rdrand`) can fail and must be trusted. [M]
* For proofs: an input, like time. A theorem holds for every value; "unpredictable" is an assumption, never a theorem.

## Environment
* `PATH` where commands are searched (an empty entry means the current directory: a trap); `HOME`; `TZ`; `TERM` kind of terminal, looked up in a terminfo table; `LANG`/`LC_*`; `TMPDIR`; `USER`, `SHELL`, `PWD`. [M; 2024 XBD 8 lists them]
* It is inherited and can be set by the caller: never trust it in a program with more rights. [R: 2024 XBD 8]

## Files under /etc (not POSIX, but expected)
`passwd`, `group` (behind `getpwnam`), `hosts`, `resolv.conf`, `hostname`, `localtime`, `os-release`, `fstab`, `profile`, `shells`. [M; hier(7) for the layout] `/bin/sh`, `/usr/bin/env` as fixed paths in `#!` lines. [M]

## Names and network
* `uname` gives system, node name, release, version, machine. [R: 2024 `uname`; M] Build scripts branch on it: an unknown system name breaks many. [M]
* `gethostname`; names to addresses by `getaddrinfo`. [R: 2024 has these pages; M] Network byte order is big-endian. [M]
* A network is a large separate system (drivers, IP, TCP, DNS, TLS). Nothing in LB needs it yet.

## Also asked for
Memory (`malloc`, `mmap`), `isatty`, terminal size, `atexit`, `errno`, the current directory. [M]

## Smallest version to promise
"The start record holds: arguments, a list of environment strings, the handles, and (if granted) a time and a random seed. The program learns nothing else except by requests." This is one definition that the theorems can speak of.

## Owner decides
* Environment or not (topic 2). The `uname` answer (pick one name and keep it).
* Randomness: source, and whether it is a right (INDEX 12). Network: in or out of the first specification (my view: out).

## Can wait
`/etc` files, terminfo, hostnames, all networking.
