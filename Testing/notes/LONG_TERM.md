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
11. **Networking, to get started: a C stack in the box** (lwIP, BSD-3-Clause, compiled with `leanbox-cc`), untrusted, later one in Lean. Missing first: a right "send and receive packets" with the card's driver behind it (only this program has it), and a clock right, for timeouts. For the specification: a program that may read a secret and may also send packets can give the secret away; so the two rights are kept in different programs, and what passes between them is a rule of its own. The stack sees what it carries: encryption (SSH, TLS) belongs into the program behind it, so that the stack sees only encrypted data.
12. **Memory managed by hand, to compete with C on speed.** A big wish; the owner decides the specification. What every feature has to leave open until then: `MEMORY_BY_HAND_OPEN.md`.
13. **A screen manager of our own that speaks basic Wayland,** in Lean, with the tiling of point 7 inside. Wayland is a protocol, messages between programs and the screen manager, so programs could be recompiled for it; many also need graphics and font libraries. Not a port of wlroots: most of it talks to Linux's graphics, input and sessions. **Order, each with the guarantees of point 2:** (a) one program at a time, fully proved; (b) several processes; (c) messages between them (pipes, too); (d) shared memory for the contents of windows; (e) this. Before that, the port of xmonad's core runs as a single process (the window manager demo); its lists of structures and functions as values have to come into nano first.
14. **Network code: proved by somebody, where it exists** (owner, 2027-01-01). Looked at, READMEs only: no proved SSH program found. OpenSSL 4.1.0's TLS 1.3 client, proved by Axiom (AxiomMath/lean-openssl, Apache-2.0), in its WebAssembly form. TCP in Lean with a proved ARM64 kernel on DeepMind's model, the one our ARM proof uses (SamuelSchlesinger/tcp-lean, MIT; no congestion control): the nearest to a stack of our own. HACL*: proved crypto in C. A proof about one compiled form says nothing about another; what the box promises holds for all of them.
15. **The T480's network** (owner, 2027-01-01: a stack, and the Wi-Fi driver from Linux). Which chips it has, `lspci -nn` will say; expected from memory: cable Intel I219 (Linux `e1000e`), Wi-Fi Intel 8265 (Linux `iwlwifi`). Lines counted today:
    | | lines | licence |
    |---|--:|---|
    | Linux `e1000e`, all its chips | 30,529 | GPL-2.0 |
    | Linux `iwlwifi`, all its chips, and below it `mac80211` 97,355 and `net/wireless` 60,388 | 188,476 | GPL-2.0 or BSD-3-Clause; the other two GPL-2.0 |
    | OpenBSD `if_iwm.c`, this generation of Wi-Fi chips only (needs OpenBSD's own, small 802.11 code, not counted) | 12,243 | ISC, and BSD/GPL-2 parts |

    **Order proposed:** (a) a right "send and receive packets" and a virtual card in QEMU; (b) lwIP in a box on it; (c) the cable of the T480; (d) Wi-Fi, from OpenBSD's driver, with Linux's as the reference. Wi-Fi needs besides: Intel's own firmware for the card (closed, loaded at each start), WPA2 with the password, randomness, a clock.
    **The card is not trusted:** it reads and writes memory by itself (DMA). So the driver runs in a box, and the IOMMU (VT-d) has to hold the card to the driver's buffers; without it a mistake of the driver or a hostile firmware reaches all memory, and no proof about ring 3 helps. The IOMMU comes before (c).
    **Who may do what** (owner): the small proved core alone decides who reads or writes which blocks of the disk. Network code and the card's driver run in the box, with no right to files but what is given to them. The disk's driver is trusted: small, checked with special care, and the IOMMU holds the disk, too, to the buffers of the driver. Order: the two x86 jobs (proved switch code in use, one theorem), IOMMU, disk driver, then (a) to (d).
    **Decided** (owner, 2027-01-01): TLS is OpenSSL at the commit that Axiom's proof names. The Wi-Fi driver takes only what the T480's own chip needs. The owner confirms: the T480 has the usual Intel chips (exact numbers still to come).
16. **LeanBox's limits go up later** (owner, 2027-01-01): program size (1 MiB today), and memory that a program asks for while it runs (today: what it has at the start; `malloc` up to 16 MiB inside that). One request with a limit chosen at the start, on the same contract as in `MEMORY_BY_HAND_OPEN.md`. After the one theorem for x86.
17. **Milestones in between** (owner, 2027-01-01): the midterm goal is **an SSH login shell**; on the way there, **vi**. After the two x86 jobs (proved switch code in use, one theorem).
    **vi** (busybox's first) needs three things, all of them needed by SSH as well:
    * *Keys while it runs,* as a right given at the start. Ctrl-C stays with the system, always.
    * *A part of the screen that it may fill,* letter by letter, drawn by the system. The system's own line stays outside of it and says which program has the keys, so that no program can imitate the prompt or ask for a password in the system's name.
    * *Saving.* Into a space of `w:` today; into a file by the proved file commands, or a file manager program with rights for one file.
    The three change what LeanBox promises: the new sentences go to the owner before anything is built.
    **SSH as a client** adds: packets, a card driver behind the IOMMU, a clock, randomness, key files for one program only, waiting for the first of several things. **With a login shell on our side** it adds processes, pipes and the shell itself (branch keep_round1_musl, `libc/NETWORK.md`).

**MUST FIX before shipping:** `MUST_FIX_RANDOMNESS.md` (one source of random numbers today), `MUST_FIX_TYPE_ENCODING.md`, `MUST_FIX_NAT_64BIT.md`.

18. **File systems:** `FILE_SYSTEMS.md`. The core knows blocks only; a file manager in the box, one per file system, behind a few atomic operations. Stand-in: our FAT32 commands.

19. **The T480 as a test machine** (owner, 2027-01-01): once an SSH login works, the owner opens an SSH access to the T480, so that new versions can be tried on it from outside. To settle first: LeanBox itself is replaced in such tests, so a broken one cuts the access off: a second way in is needed (restart into the last good version, or a second computer beside it). Only a test machine without private data; random numbers mixed first (`MUST_FIX_RANDOMNESS.md`). Real hardware only with the owner's yes.

20. **A memory limit per program, set by whoever starts it** (owner, 2027-01-01), along with its rights on the disk. Too little: the program stops with the error for it, never a wrong answer (`nano_outcome`).

21. **A small web server** (owner, 2027-01-01; long-term), after the design of github.com/ryanflynndev/coil (114f5df, Apache-2.0, 645 lines): one connection after the other, HTTP/1.1 with limits for header and body, routes by exact match, JSON checked, not read. Looked at:
    * It is written in Rattle (github.com/anthropics/rattle, Apache-2.0, a research preview), which looks like Rust. Its own README: the build proves memory safety; that an answer is the right one is "still open work"; sockets and time limits are outside of the proof.
    * Its intermediate form is Rattle's MIR: blocks, places, borrows. nano's is a language of values without places. So nothing of the code goes through nano; the design is taken over, with credit, and written in Lean.
    * **Possible without any network:** one request (bytes) in, one response (bytes) out is a pure function, like our tools: parser, routes, response with a theorem, tested against Coil and nginx. The network part waits for packets, card driver, clock and waiting (`libc/NETWORK.md`).

22. **Users and permissions as on Linux** (owner, 2027-01-01; later). Owners, groups, `rwx`. They are a matter of the file manager and the login, not of the core: the core goes on knowing only blocks and the rights that a program was given at its start (point on rights chosen before it runs). The file manager turns "this user may read this file" into such rights. So a mistake there can give a program a wrong file, but no program gets past what it was given. Needs: login, a file system that stores owners (FAT32 has none), several programs at once.

23. **Trusted services, a middle level** (owner, 2027-01-01): a trusted clock, a tool like htop that we write, a starter like systemd run as processes of their own, outside the core, with special rights. Proposal: no common "middle" right, but for each service exactly its own, given at the start:
    | service | its special right | not |
    |---|---|---|
    | clock | read the clock chip; others ask it by message | disk, screen |
    | htop | SEE the list of processes, their memory, time and rights | stop a process (a right of its own) ; look into one's memory |
    | starter | start the services named in a list, with the rights in that list, and again if one dies | give more than the list says |
    | file manager | one partition | others |
    Open: what the core itself needs from the clock (rights that expire): then the clock is trusted for that, too. Needs: several programs at once, messages.
    **The clock, split** (the owner: "not full monolithic, ill decide about these later"): a counter in the core that only goes forward, for limits and rights that expire; the date as a service. Rule of thumb: in the core is only what the core needs to keep its own promises.
