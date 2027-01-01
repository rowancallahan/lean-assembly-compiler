<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A small system in Lean, started by the firmware (GPL branch)

A read-only BusyBox-like command line, later with drivers of its own for disk, keyboard and screen, written in Lean and compiled by nano.
**This branch is GPL-2.0-only and has a history of its own. It is never merged into the Apache-2.0 branches, and no code is copied from here to there.**
It is kept apart so that code may be ported from Linux and seL4, which are GPL-2.0-only.

## Rules
1. Every file starts with an SPDX line. New and ported kernel-level code: `GPL-2.0-only`. Two files that all machines share, and the files that go into every C program, are `Apache-2.0 OR GPL-2.0-only` (CREDITS.md).
2. A ported file names, at its top: the project, the file it comes from, the commit, the copyright lines of the original, and what was changed. The table in `CREDITS.md` gets a line in the same commit.
3. Before porting, look at the SPDX line of the original. Only GPL-2.0-only, GPL-2.0-or-later and licences compatible with them (MIT, BSD-2-Clause, BSD-3-Clause, ..) may come in. Apache-2.0 code of others may not: it is widely read as incompatible with GPL-2.0-only.
4. Nano itself (Apache-2.0) is not in this branch. It is a tool, used from a fixed commit of `keep_round1_final-green`.
5. Nothing here is made or endorsed by the Linux or seL4 projects, and nothing proved about seL4 is proved about this code.
6. Written with the help of an AI tool, as the commit messages say. Linux asks that a human reviews such code and signs it off before it is sent to them; nothing here has been sent.

**The first goal is in `TRUSTED_SCREEN.md`:** the screen shows what was typed and what the tools gave, and nothing else, with theorems. **What for: looking at files that may be hostile, `SAFETY.md`.**

## How to run it
nano is needed as a worktree at its fixed commit: `git worktree add --detach ../nano cdec48c6ded4c0fd603a08db4990624773d4cbe3`; then Lean 4.35.0-rc3, and for the machine `qemu-system-x86 ovmf mtools gcc-mingw-w64-x86-64`.

    ./check.sh LEAN ../nano              # the theorems (proofs/), about a minute the first time
    start/build.sh OUT ../nano           # OUT/small.efi, medium.efi, large.efi: one of them is EFI/BOOT/BOOTX64.EFI on a FAT32 stick
    test/host.sh OUT                     # OUT/host: the base and the programs under Linux, with a firmware made of C for the tests
    test/gate.py OUT ../nano             # after qemu.py: the memory at the start, and each call of the firmware against its contract
    test/dirty.py OUT ../nano            # the same: the base makes its memory zero, also if it was not
    test/fuzz.py OUT LEAN 1000           # the programs against the specification, run by Lean; two of three sessions are hostile
    test/listing.py OUT 1000             # `ls` and `cat` on damaged and hostile disks, against a second reading of FAT32
    test/disks.py OUT LEAN 1000          # sessions on up to three bad disks: that second reading says what is there, the specification what is shown
    test/stops.py OUT                    # records just outside the bounds, made by hand: the base must stop
    test/slow.py OUT                     # disks made to cost time, or to stop the machine
    test/qemu.py OUT LEAN 10             # the real thing: keys in, picture read back
    test/big.py OUT LEAN ../nano         # the same on screens of 3840 x 2160 and 1920 x 1200
    test/evil.py OUT LEAN                # after start/build.sh: bad disks beside a good one, in QEMU
    test/start.py OUT ../nano            # after qemu.py: does the base start the programs as the theorem wants it?
    test/wishes.py OUT ../nano           # the small examples of NANO_WISHES.md: which of them nano takes
    test/font.sh OUT LEAN                # the font in the .efi files is the one of the theorem
    test/files_spec.py LEAN              # the definitions of spec/Files.lean on disks damaged by hand
    test/files_host.sh LEAN              # after check.sh: LEAN/files_run, the library of files/ as a program of this machine
    test/crash.py LEAN/files_run 1500    # every operation, stopped after every write, and with any of the writes since the last flush: old tree or new?
    test/faults_files.py LEAN            # planted mistakes in files/Change.lean must be noticed
    files/nano/build.sh OUT ../nano      # OUT/f/change.x86, the nano program, and OUT/f/host, which runs it on disk images
    NANO="OUT/f/host OUT/f/change.x86" test/crash.py LEAN/files_run 1500      # the same, and nano gives the same orders as Lean
    test/faults_nano.py LEAN OUT ../nano # planted mistakes in the nano program must be noticed
    files/process/build.sh OUT; gcc -O2 test/process_host.c -o OUT/p/host      # after nano/build.sh: the commands for the sandbox, and a host that runs them under Linux
    PROC="OUT/p/host OUT/p" test/crash.py LEAN/files_run 1500      # the same, and these processes ask for the same writes as Lean
    test/faults_process.py LEAN OUT      # planted mistakes in files/process/run.S and rounds.lean must be noticed
    test/program_files.py OUT      # broken program files, in QEMU: each is refused, and nothing is written; 1 minute
    test/files_obey.py OUT LEAN ../nano      # `Obey`, record by record, while commands on files run; 25 minutes
    test/files_box.py OUT LEAN 72      # after sandbox/build.sh, in QEMU, in the sandbox: a session, what the disk gets, errors of the disk, and kill -9 at random moments
    test/files_groups.py LEAN/files_run DIR      # which writes share 4096 bytes with something in use
    files/workspace.py IMAGE [FIRST]    # once, for a new workspace: clusters of 4096 bytes in line with the disk, and the count of free clusters "unknown"
    test/files_cost.py LEAN/files_run    # what the look at the whole tree costs: 1 GiB, 10,000 files
    test/faults.sh OUT LEAN ../nano      # planted mistakes must be noticed
    code/run.sh OUT LEAN ../nano   # theorem 6, as far as it is; builds the proof tool of nano in that worktree
    code/x86.sh OUT ../nano        # the same on x86-64; needs Kraken in ../deps/kraken, at 120924f904a2c541a446c2cd898a24b44c0181a7
    code/base.sh OUT LEAN ../nano  # after check.sh and x86.sh: the machine code of the base: `trusted_screen`, `never_written`, `goes_on`
    code/change.sh OUT LEAN ../nano     # after check.sh and files/nano/build.sh: the machine code of files/nano/change.lean: `code_ends`, `code_strikes`
    code/carry.sh OUT LEAN ../nano      # after change.sh: the bytes of files/process/rounds.lean and of the nano program together: `typed86`, and with the sandbox and a power cut: `saved`, `joined`, and with the base: `machine_files`; from Enter on: `enter_machine`
    test/run_decoder.sh LEAN ../nano    # nano's decoder knows each instruction of files/process/rounds.lean
    test/entry.py OUT LEAN ../nano       # the start on other machines: PGE, PCID, no AVX, little memory, an NMI
    test/memory.py OUT LEAN 3 1 ../nano  # the screen with 2G, 2700M, 6G, on two boards
    test/faults_base.sh OUT LEAN ../nano       # planted mistakes in base.lean and entry.S must be noticed
    test/shell.py OUT LEAN 3000          # the draft of a shell (spec/SHELL.md, not on the screen yet) against the real bash, and nano/parse.lean against the draft; then test/faults_shell.sh OUT LEAN

| | |
|---|---|
| `spec/Session.lean` | what must be on the screen: read this first |
| `spec/Listing.lean`, `spec/Find.lean`, `spec/Volumes.lean` | what `ls` and `find` show, and what is at a path like `1:/dir/a.txt`. `spec/README.md`: all that has to be read |
| `FILES.md`, `spec/Files.lean` | changing files: the plan, and what is to be proved. `files/Change.lean`, `files/nano/change.lean`: `write append delete rename mkdir rmdir`, tested; `proofs/Others.lean`: `right`, the whole promise for the Lean function; wherever its orders stop, the old tree or the new one. `proofs/NanoRight.lean`: the nano program writes these orders and nothing else; `code/Change86.lean`: so does its machine code, or it gives up and writes nothing. `spec/Wanted.lean`: which operation a typed line means; `proofs/CarryStart.lean`: the machine code around it, `files/process/rounds.lean`, begins where the process begins, takes the typed words and asks the system for these orders and nothing else; `code/Carry86.lean`: so do the bytes of both together, on Kraken's x86-64; `code/Saved86.lean`: `saved`, the same with the rules of the sandbox and a power cut: old tree or new, and nothing outside of the partition changes. Of `run.S` nothing is proved |
| `proofs/` | theorems 1 to 5 of `TRUSTED_SCREEN.md`. Theorem 1 (`screen_shows`, `Drawn.lean`) is about the Lean source of the programs and a definition of the loop in Lean, for `cat cmp du echo find grep head help hex ls sha256sum sort strings tail wc`; `HexView.lean` and `Hashing.lean`: `hex` and `sha256sum` do what `spec/Hex.lean` and `spec/Sha256.lean` say, for every input, `CmpView.lean`, `DuView.lean` and `HelpView.lean` the same for `cmp`, `du` and `help`; `Path.lean` and `Dir.lean` are about the disks; the compiler is in `ASSUMPTIONS.md`. `Base.lean` to `Whole.lean`: `drive`, and the whole machine with it (`whole`): whenever it waits for a key, every byte of the screen is right. `Speaks.lean`: a small world in which it does wait for a key |
| `nano/` | the programs: `step` (the command line), `path` (what a path means), `dir` (the entries of a directory), `once` (does a name stand there exactly once), `list` (they as text), `tree` (`find`), `pixels` (the picture), `hex`, `sha256sum`, `cmp`, `du`, `help`; the other tools are nano's; `drive`: what the machine does next; `swap` for screens that want red first |
| `code/` | `Image.lean`: the theorems about the bytes of the base on Kraken's x86-64: `trusted_screen`, `never_written` (no disk is written) and `goes_on` (it does not stop by itself), and what they assume, in one structure. `Meets.lean`: that these assumptions can be met. `Part.lean`: a run on part of the memory is a run on all of it (may also go into nano's Apache-2.0 repository). Theorem 6 as far as it is: the code that nano gives for x86-64 computes our Lean functions, how much memory it needs, and how long its lists get |
| `start/` | what the firmware starts, without C: `base.lean`, the base as machine code, and `entry.S`, 26 instructions that Lean's model has no words for (`ENTRY.md`). Between them runs `prep`, also from `base.lean`: it takes the memory and makes the page tables. Proved except for `entry.S` and the firmware. The two earlier versions, partly in C (`boot.c`, `efi.c`), were taken out; the last commit that has them is 0b7ae027a75a6bda722d776f03874d08d112b44e |
| `ASSUMPTIONS.md` | what has to be believed |

## What to type
`help` lists the tools, one line each.
`ls`, `ls EFI`, `cat a.txt`, `grep rent notes.txt`, `head -n 20 big.txt`, `sort < a.txt | wc -l`. `find sub | grep TXT`: all that is below a directory. With several disks `ls` lists them, and every path needs its number: `cat 1:/a.txt`. A disk that cannot be used is in this list too, with the reason. ` long 'Rent 2026.txt'` behind a name in `ls` is the name that Windows shows; type the short one in front of it. `\u00fc` is a letter that is not ASCII. A short name with a mark, `M\x9aLLER.TXT`, is typed as it is shown: `cat M\x9aLLER.TXT`.
An output that is too long ends with a yellow line: how much is missing. **Ctrl-F** shows the next page of the last output, **Ctrl-B** the one before; each says how much is before and behind it. A page comes below what is there; nothing is written over. `hex a.bin` shows 16 bytes in a line: the place of the first, their numbers, and the bytes as letters, with a dot for one that is not visible (so a dot there may be a dot or not; the numbers say it). A file of more than 192000 bytes gets too long for it: `tail -c +200001 big.bin | head -c 5000 | hex`, and then the places count from there. `sha256sum a.bin` shows the hash, without the name. `strings a.bin`: the pieces of a file that can be read. `cmp a.txt b.txt` says in which byte and line the two differ first, or that they are the same; both together may have 899996 bytes. `du DIR` adds up the sizes in what `find DIR` shows, and says how many of its lines it could not count: then something was not looked into, and the sum is too small.
A line that is higher than a page is counted, not shown; it can be read with `tail -c +5000 big.txt | head -c 1000`. The PgUp and PgDn keys do nothing yet: the firmware reports them in another way, which the base does not pass on.

Files made to deceive, in QEMU: green is typed, grey comes from a tool, red is a message; blue letters are marks.

![files made to deceive](screen.png)

## First scope
Reading only: the 46 tools, `ls`, `find`, `du`, `file`, a command line with `<` and `|`. Raw sectors, keyboard and screen through the UEFI firmware first; files are found by our own proved FAT32 reader. Nothing here writes to a disk.

## Open, for the owner, before a binary is published
Nano's prelude (Apache-2.0) can end up in a compiled program. The owner can also license their own part of it for use here; parts written by others need a look first.
