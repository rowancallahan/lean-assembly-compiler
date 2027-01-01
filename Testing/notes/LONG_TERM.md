# Where this goes in the long run (the owner's wishes, 2026-12-31 and 2027-01-01)
Nothing here is being built now unless it says so. More on single points: `OS_IDEAS.md`, `MEMORY_IDEAS.md`, `FUTURE_HARDWARE.md`.

1. **Every tool rewritten in Lean, proved, compiled by nano directly for our own system.** C programs in LeanBox (musl, `leanbox-cc`; running today: 40 tools, Lua, SQLite in memory) are a stopgap, and something to compare with.
2. **The kernel stays small and keeps the guarantees that seL4 has:** the code does what the specification says; nothing changes, and nothing is learned, without a right (timing excepted); a child never gets more than its parent; all of it about the machine code. Pipes and processes come into it under this condition. Adapters, file managers and drivers are programs outside it.
3. **Rights chosen when a program is started:** the main user starts a program with a part of their own rights, per file through a manager program; nobody can edit the table of rights.
4. **Errors and tools as POSIX says; the shell, too.** Base for its specification: Smoosh. What only bash has comes later.
5. **Parity with Alpine's basic system,** step by step: tools that read and print; tools that change files; shell and pipes; start, services, users; network and packages; a desktop.
6. **A package manager of our own with the ideas of Nix:** packages are read-only and named by a hash; a program gets rights to exactly the packages that it needs. No fork of Nix; Nix on another computer could build for us.
7. **The window manager as a port of xmonad** (BSD-3-Clause, credit in CREDITS.md). Its core, `XMonad/StackSet.hs`, is 589 lines of pure functions, and was written and proved in part in Coq before (github.com/wouter-swierstra/xmonad): a good first piece to port.
8. **Drivers:** keyboard, screen and main disk trusted; others in a box. NVMe first.
9. **Unchanged Linux programs:** only by an adapter outside the kernel; a whole Linux as a guest (Sway, Thunar) needs a hypervisor: branch keep_round1_linuxmap, `notes/linux/`.
10. **Lean functions down to gates,** last of all.
