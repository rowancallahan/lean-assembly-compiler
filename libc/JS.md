<!-- SPDX-License-Identifier: GPL-2.0-only -->
# JavaScript in the box: QuickJS, a trial (2027-01-01)
QuickJS 0.19.0 (quickjs-ng, MIT), its C unchanged, runs in LeanBox in QEMU: 814880 bytes, files in memory. `js/build.sh DIR MUSLDIR`, `js/test.py OUT DIR`. At the prompt: `r:2 qjs script.js`, or `-e`.
**Result:** 89 of 89 scripts print what the same QuickJS prints on Linux: 84 of its own tests, three of ours (classes, generators, async, big numbers, proxies, regular expressions; files in memory; an error with its place), and two libraries from npm, unchanged but for one line in front of the second: zod 3.23.8 and diff 5.2.0. 44 of its tests were left out (they ask for time, threads, other programs, or fail on this Linux). A small script: about 1.5 s from Enter to the next prompt in QEMU.
![scripts at the prompt](js/screen.png)
**A stand-in:** the box has no clock, and QuickJS stops without one. `clock.c` answers with a count, not with a time. So `Date` is wrong and timers do not wait. To be replaced when programs may ask for the time.
**Not there:** network, other programs, threads, an interactive prompt (not tried), modules from npm by name.
**OpenCode** itself does not run with this: version 1.19.6 for Linux is one program of 216 MB with Bun inside, and uses Bun's own functions, threads, processes and the network. See Testing/notes/OPENCODE_LATER.md on keep_round1_extras.
