<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A small system in Lean, started by the firmware (GPL branch)

A read-only BusyBox-like command line, later with drivers of its own for disk, keyboard and screen, written in Lean and compiled by nano.
**This branch is GPL-2.0-only and has a history of its own. It is never merged into the Apache-2.0 branches, and no code is copied from here to there.**
It is kept apart so that code may be ported from Linux and seL4, which are GPL-2.0-only.

## Rules
1. Every file starts with an SPDX line. New and ported kernel-level code: `GPL-2.0-only`.
2. A ported file names, at its top: the project, the file it comes from, the commit, the copyright lines of the original, and what was changed. The table in `CREDITS.md` gets a line in the same commit.
3. Before porting, look at the SPDX line of the original. Only GPL-2.0-only, GPL-2.0-or-later and licences compatible with them (MIT, BSD-2-Clause, BSD-3-Clause, ..) may come in. Apache-2.0 code of others may not: it is widely read as incompatible with GPL-2.0-only.
4. Nano itself (Apache-2.0) is not in this branch. It is a tool, used from a fixed commit of `keep_round1_final-green`.
5. Nothing here is made or endorsed by the Linux or seL4 projects, and nothing proved about seL4 is proved about this code.
6. Written with the help of an AI tool, as the commit messages say. Linux asks that a human reviews such code and signs it off before it is sent to them; nothing here has been sent.

**The first goal is in `TRUSTED_SCREEN.md`:** the screen shows what was typed and what the tools gave, and nothing else, with theorems. **What for: looking at files that may be hostile, `SAFETY.md`.**

## First scope
Reading only: the 46 tools, `ls`, `find`, `du`, `file`, a command line with `<` and `|`. Raw sectors, keyboard and screen through the UEFI firmware first; files are found by our own proved FAT32 reader. Nothing here writes to a disk.

## Open, for the owner, before a binary is published
Nano's prelude (Apache-2.0) can end up in a compiled program. The owner can also license their own part of it for use here; parts written by others need a look first.
