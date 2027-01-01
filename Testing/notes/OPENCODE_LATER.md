# OpenCode in LeanBox: a goal for much later
Owner, 2027-01-01: run OpenCode as a program in the box "and be able to set its permissions"; "it needs internet and a bunch of other ones". Nothing to build now.
OpenCode: an open coding agent (github.com/anomalyco/opencode), TypeScript, run by Bun; MIT (its LICENSE file looked at).

**What it needs, against what there is**
| need | today |
|---|---|
| network with TLS, the clock, good random numbers, root certificates | ping and curl run on Linux through our musl; no network in the box |
| files with folders; to watch a project folder | files in memory only; the owner designs files |
| start programs (git, a shell, search tools, compilers) and read what they print, several at once | one at a time; `share:` is being built; no pipes |
| a terminal: keys, colours, size | keys proved; screen next |
| a JavaScript runtime: Bun is large, uses threads and makes machine code while it runs | 1 MiB for a program, about 55 MiB of memory, no memory that is writable and then runs |
| several hundred MB of memory (guess, to be measured) | see above |
Bun can also compile ahead of time without making code at run time (1.5, December 2026): the way to look at first.

**Tried on 2027-01-01:** JavaScript itself runs in LeanBox (in QEMU): QuickJS, 815 KB, 89 of 89 scripts as on Linux, among them zod and diff from npm (libc/JS.md on keep_round1_musl). OpenCode 1.19.6 for Linux is one program of 216 MB with Bun inside: 200 times too large for the box today. The step between: our own small agent in JavaScript on QuickJS, which may use such libraries.

**Steps.** 1. A small agent of our own in C or MicroPython: one model, read file, propose a change, run one allowed program. It needs little more than curl and files, and shows whether the rights are the right ones. 2. Git and a shell. 3. OpenCode itself, when processes, threads and memory are there.

**The rights, the reason to do it here.** An agent reads text from strangers and can be talked into things, so its own questions ("may I run this?") are no protection. What LeanBox gives holds whatever the model says:
- read and write one project folder, nothing else; keys and passwords are never in reach
- network only to the address of the model, through the firewall process. Until there is one: everything it can read can leave the machine
- programs that it starts get the same rights or fewer, without network (`share:`)
- the key for the model stays with the firewall process, which adds it: the agent never sees it
- a limit on time and memory; a list of what it started and wrote; changes to a copy of the folder, which the user takes over or throws away
Good as a group of rights with a name ("agent").
Sources: https://github.com/anomalyco/opencode · https://bun.com/bun-aot-how
