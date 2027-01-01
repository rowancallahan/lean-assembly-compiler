# 3. Files

Marks: **[R: where]** read, **[M]** memory. "2024" = POSIX.1-2024.

## What it is
A file is a byte array with facts (size, owner, mode, times); a directory maps names to files. A program names a file by a path and then uses a small number, the descriptor.

## What programs rely on
* Descriptor → "open file description" (holds the position, flags) → file. Copies made by `fork`/`dup` share the position. [R: 2024 `fork`]
* A name is 1..NAME_MAX bytes, any byte but `/` and NUL; it need not be text. Only `A-Z a-z 0-9 . _ -` are portable. [R: 2024 XBD 3]
* Paths resolve component by component, from `/` or the current directory (or a directory descriptor: `openat`). [R: 2024 XBD 4.16]
* Hard link: a second name for the same file. Symbolic link: a file holding a path. Deleting a name keeps the data while somebody has it open. [R: 2024 `rename`; M]
* **`rename` replaces atomically**: the new name always shows the old file or the new one. The standard says this for other running threads, not for power cuts. [R: 2024 `rename`]
* `O_CREAT|O_EXCL` creates only if absent, atomically, and refuses a symlink. `O_APPEND` writes at the end. [R: 2024 `open`]
* Must exist: `/`, `/dev/null`, `/dev/tty`, `/dev/console`, `/tmp` (contents need not survive). [R: 2024 XBD 10]

## Traps
* **Power cuts**: a successful write is only in memory. `fsync` asks for the storage device; what that means is implementation-defined. [R: 2024 `fsync`] On Linux the new name needs an `fsync` of the directory too. [R: fsync(2)] A failed `fsync` may have dropped the data; retrying can falsely succeed. [M] Safe replace: write a new file, fsync it, rename, fsync the directory. [M]
* `..` after a symlink goes to the parent of the link's target, not back where you came from. `/..` is `/`. [R: path_resolution(7); M] Linux follows at most 40 links. [R: same]
* **Check then use** races: between `stat` and `open` the name can change. Use descriptors and `openat`, not paths twice. [M]
* **Temporary files**: predictable names in the shared `/tmp` let another user plant a link. Use `mkstemp`, never `tmpnam`. [M]
* Permissions: read/write/execute for owner, group, others; on a directory "x" means "may pass through". `umask` removes bits from every new file. [M; 2024 `umask`] Removing a file needs write on the **directory**. [R: 2024 `rename` for renaming]
* Locks (`fcntl`) are advisory. The classic ones belong to the process and vanish when **any** descriptor of the file is closed [M; 2024 `close`]; 2024 adds per-open-file (OFD) locks. [R: 2024 `fcntl`]
* Odd names: newline, space, a leading `-`, invalid UTF-8, terminal escape codes. Scripts that split on spaces break. [M]
* Disk full or I/O error can show up only at `close` or `fsync`. [M]
* `/proc` is not POSIX, but many programs expect `/proc/self/...`, and `ps`, `top` read it. [R: proc(5); M] `/dev/zero`, `/dev/urandom` likewise. [M]

## LB today
Only blocks: read, write, flush, with rights as block ranges. File programs do FAT32 themselves: names 8.3, no links, no modes. [R: keep_round1_sandbox guest/README; keep_round1_posix TOOLS.md]

## Smallest version to promise
1. "A handle reaches only its file; a write changes only that file's bytes."
2. "After a power cut each file replaced by `replace(name, bytes)` holds the old bytes or the new; if the call returned ok, the new." (Assumes a disk that keeps what it confirmed.)
No links, no modes, no locks, no in-place rename across directories.

## Owner decides
* Paths from a global root, or only relative to a directory handle (my view: only handles: no `..`, no root, rights are visible).
* File system in the kernel or in a program (INDEX 5). Which disk format.
* Symlinks at all (my view: no). Timestamps at all (they need time, topic 1).

## Can wait
Hard links, sparse files, locks, mmap, extended attributes, `/proc`, quotas, several mounted file systems.
