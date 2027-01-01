<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Credits
One line for each ported file. Nothing from Linux or seL4 has been ported into this branch yet. nano, its tools, `fat` and the fonts are not copied: the scripts read them from a worktree of nano's fixed commit cdec48c6ded4c0fd603a08db4990624773d4cbe3; `code/run.sh` runs nano's proof tool from the same commit. The commits in the table say from which one a file was taken.

| file here | from (project, path, commit) | copyright | licence | changes |
|---|---|---|---|---|
| `nano/pixels.lean` | nano, `Testing/programs/drivers/nano/screen.lean`, 5850fd92 | the owner of both repositories | Apache-2.0 there | made new after it: cells instead of a text, bars, two colours that are fixed |
| `nano/dir.lean`, `nano/list.lean`, `spec/Listing.lean`, `proofs/Dir.lean`, `proofs/Entries.lean` | nano, `Testing/programs/drivers/nano/fat.lean` and `proofs/fat.lean`, 5850fd92 | the owner of both repositories | Apache-2.0 there | new, after the pattern of `fat`; they stand on its functions and theorems, which are read from nano |
| `check.sh`: PageWalk.lean, made at each check, not kept here | nano, `Testing/programs/drivers/proofs/boxtables.lean` and `proofs/lib/Words.lean`, cdec48c6 | the owner of both repositories | Apache-2.0 there | nothing: how page tables are read, `walk`, with three theorems |
| `test/listing.py` | nano, `Testing/programs/drivers/fat_model.py`, 5850fd92 | the owner of both repositories | Apache-2.0 there | written anew for directories |
| `spec/Sha256.lean` | FIPS 180-4, "Secure Hash Standard", August 2015 | NIST, a work of the government of the United States | no copyright there | the definitions written in Lean; the constants computed from the primes, and compared with Python's hashlib through the hashes |
| `start/entry.S` | nano, `Testing/programs/uefi/boot.c`, 5850fd92, by way of our `boot.c` and `efi.c`, which are gone | the owner of both repositories | Apache-2.0 there | the memory window, its tables, AVX and the change to them; the tables are made by `prep` in `start/base.lean` now; the gate is new |

**Under both licences**, `Apache-2.0 OR GPL-2.0-only`, as the owner has decided for the part that all machines share: `spec/Sandbox.lean` and `proofs/Confined.lean`. Both were written here, from nothing else. The same, since the owner decided so, for the files that go into every C program: `libc/{table.c,table.h,box.c,start.c,random.c,libc.ld}` and `guest/{guest.c,guest.h,guest.ld}`: written for this branch; the numbers of Linux's calls and errors and the layouts of its structures in them are facts of its interface, typed, not copied. The Apache-2.0 text: `LICENSE-APACHE`. All other files of this branch are GPL-2.0-only.

`nano/once.lean`, `nano/tree.lean`, `nano/drive.lean`, `nano/swap.lean`, `start/base.lean`, `spec/Find.lean`, `code/{Grow,Keep}.lean`, `code/{Part,Sem86,Bytes,Calls86,System,Image,Meets}.lean` and `code/*_room.txt` are new. `nano/path.lean` is new; what it does was C in our old `start/boot.c`, after `drivers/drivers.c` of nano, and so was a part of `drive`.

Do not use commit a8627340: a test script had written planted mistakes into its `nano/dir.lean` and `nano/step.lean`. 83b9afb0 repairs it.

Used, not copied: Kraken, a model of x86-64, https://github.com/AeneasVerif/kraken at commit 120924f904a2c541a446c2cd898a24b44c0181a7, MIT License, Copyright (c) 2026 AeneasVerif. `code/x86.sh` reads it from a clone beside this repository, for theorem 6 and `trusted_screen`. So does nano's library about it (`Testing/x86/X86K` and `Testing/x86/Spec`, Apache-2.0, at 22e13773): imported when the proofs are checked, not copied.

Read, not copied: Smoosh, a formal semantics of the POSIX shell, https://github.com/mgree/smoosh at commit cc67dbe6a4953e51431997eac025b5e3f46c3d2d, MIT License, Copyright (c) 2018 Michael Greenberg. `spec/SHELL.md` (a), (b) and (e) compares our draft with it and names its constructs; no text or code of it is here, and nothing of the libdash that it contains was used.

Idea only: asm_extern, https://github.com/kim-em/asm_extern, Apache-2.0, Lean FRO, joins machine code to Lean and proves it with a tactic that executes blocks symbolically (`asm_exec`). `walk` in `proofs/Pieces.lean` does the same in a small way for our own instructions. We know of it by description; none of its code was read here or copied.

The port of a part of seL4 is on the branch `keep_round1_sel4-port`, with its own credits.

The sandbox: `sandbox/ring.S` is new, after the pattern of nano's `Testing/programs/drivers/box.c` at cdec48c6 (Apache-2.0 there, the owner of both repositories): places in the supervisor's page, order of the switches, stubs. No text was copied. `boxtables`, `boxgates` and `fat` are read from nano's worktree when it is built.

`libc/musl.patch` is a change to musl 1.2.6, MIT, Copyright (c) 2005-2020 Rich Felker, et al.; the patch is under MIT too. musl, sbase, Lua, cJSON and sqlite are fetched by `libc/build.sh`, not copied. `libc/table.c` began as the table of the branch `keep_round1_linuxmap` at aba48b02 (GPL-2.0-only). `libc/mp/build.sh` fetches MicroPython 1.30.0 (MIT, Copyright (c) 2013-2026 Damien P. George); not copied. `libc/links/build.sh` fetches Links 2.29 (GPL-2.0-or-later, (c) Mikulas Patocka, Karel Kulhavy, Petr Kulhavy, Martin Pergel and others); not copied. `libc/net/sockets.sh` uses lwIP 2.2.0 (BSD-3-Clause) and busybox's ping and wget, fetched; not copied. `libc/term/build.sh` fetches busybox 1.36.1 (GPL-2.0-only) for its test; not copied.

`look/fonts/*.pgm` are drawn from JetBrains Mono 2.304 (SIL OFL 1.1), from Ubuntu's package; its text: `look/fonts/LICENSE-jetbrains.txt`. The colours of `look/paint.lean`: Solarized, MIT, Copyright (c) 2011 Ethan Schoonover.

`libc/net/` fetches lwIP (BSD-3-Clause), Dropbear (MIT-like), HACL* (its C: MIT) and OpenSSL (Apache-2.0); none is copied here. A program that links OpenSSL with the GPL-2.0-only files of `libc/` may not be passed on (`libc/NETWORK.md`).
