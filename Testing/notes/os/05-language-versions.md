# 5. Language and versions

Marks: **[R: where]** / **[M]**. "2024" = POSIX.1-2024.

## What it is
Locale settings change how programs treat text; version numbers say which rules hold. Both silently change what a program does.

## What programs rely on
* The **POSIX locale = C locale** must exist; it is what a C program has until it calls `setlocale`. The default of a system may be another. [R: 2024 XBD 7.2] Scripts set `LC_ALL=C` to get it. [M]
* Variables: `LC_ALL` beats each `LC_*`, which beats `LANG`. [M; 2024 XBD 8]
* A **line** ends with `\n` (one byte). A last piece without `\n` is not a line. A **text file** has no NUL and no line longer than `LINE_MAX`; many utilities are only defined on text files. [R: 2024 XBD 3]
* `sort` orders by the locale's rules, ties by byte order if the rules are not total. [R: 2024 `sort`]

## Traps
* In other locales, `[a-z]` may include capitals, sorting ignores case or punctuation, the decimal point may be a comma, dates are translated. [M]
* UTF-8: 1-4 bytes per character; bytes of `/`, NUL, `\n` never occur inside another character, so byte programs work. "Characters" (`wc -m`), case folding and column width need tables that change with each Unicode version. [M]
* Input may be invalid UTF-8; the same accented letter can be written two ways (normalisation). [M]
* Windows files end lines with `\r\n`; a script then fails with strange messages. [M]
* Versions: POSIX 2001 / 2008 (`200809L`) / 2024 (`202405L`). A C program asks with `_POSIX_C_SOURCE`; without it headers may show more names. [R: 2024 XSH 2.2; unistd.h]
* C: 2024's compiler utility is `c17` (ISO C17). [R: 2024 `c17`] C23 exists and changes meanings (e.g. `f()` means no arguments, `bool` is a keyword). [M]
* Shells: `/bin/sh` is POSIX shell (dash on Ubuntu), not bash; `[[ ]]`, arrays are bash only. [M] A script's first line `#!` names its interpreter (2024 leaves it unspecified). [M]
* Find out at run time: `uname`, `getconf`, `sysconf`, `_POSIX_VERSION`. [R: 2024 unistd.h] In practice build scripts test each feature by trying it. [M]
* Behaviour that programs see is a promise forever: Linux never changes a system call's meaning. [M]

## Smallest version to promise
"All text operations of the system are functions of the bytes alone: no locale." and "A request number keeps its meaning in all later versions; an unknown number changes nothing and returns ENOSYS." The second is a theorem about `serve` (today: unknown is refused [R: sys.lean]).

## Own versions to fix early
* nano: the language version and the Lean version a proof was made with; a program file should name the language version.
* LB requests: one version word given at start.
* Disk format: magic bytes plus version at the start; an unknown version is refused, never guessed.
* Program file format: the same, even if the first one is raw bytes (today raw, up to 1 MiB [R: guest/README]).

## Owner decides
* C locale only (my view: yes). Which POSIX edition to cite (my view: 2024). Whether to claim POSIX at all: conformance is certified and needs far more (my view: never claim it; say "follows page X").

## Can wait
Other locales, message translation, `localedef`, Unicode tables, C toolchain.
