<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Credits
One line for each ported file. Nothing from Linux or seL4 has been ported into this branch yet. nano, its tools, `fat` and the fonts are not copied: the scripts read them from a worktree of nano's fixed commit 5850fd92655c4cbfea714d8201de38fe837cbdd3; `code/run.sh` runs nano's proof tool from a worktree at cda6fcdf858504916394ed47fea22effc7cde2bc.

| file here | from (project, path, commit) | copyright | licence | changes |
|---|---|---|---|---|
| `nano/pixels.lean` | nano, `Testing/programs/drivers/nano/screen.lean`, 5850fd92 | the owner of both repositories | Apache-2.0 there | made new after it: cells instead of a text, bars, two colours that are fixed |
| `nano/dir.lean`, `nano/list.lean`, `spec/Listing.lean`, `proofs/Dir.lean`, `proofs/Entries.lean` | nano, `Testing/programs/drivers/nano/fat.lean` and `proofs/fat.lean`, 5850fd92 | the owner of both repositories | Apache-2.0 there | new, after the pattern of `fat`; they stand on its functions and theorems, which are read from nano |
| `test/listing.py` | nano, `Testing/programs/drivers/fat_model.py`, 5850fd92 | the owner of both repositories | Apache-2.0 there | written anew for directories |
| `start/efi.c` | nano, `Testing/programs/uefi/boot.c`, 5850fd92, by way of `start/boot.c` | the owner of both repositories | Apache-2.0 there | the memory window; each program has its own place |
| `start/entry.S` | the same, by way of `start/efi.c` | the owner of both repositories | Apache-2.0 there | the tables, AVX and the change to them, now in assembly; the gate is new |
| `start/boot.c`, `start/find.h` | nano, `Testing/programs/uefi/boot.c` and `drivers/drivers.c`, 5850fd92 | the owner of both repositories | Apache-2.0 there | kept: the memory window (`t0`, `take`, `setup`, `run`), the loop around `fat`; new: raw sectors and picture through the firmware |

`nano/once.lean`, `nano/tree.lean`, `nano/drive.lean`, `nano/swap.lean`, `start/base.h`, `start/base.lean`, `spec/Find.lean`, `code/Grow.lean`, `code/{Part,Sem86,Bytes,Calls86,System,Image,Meets}.lean` and `code/*_room.txt` are new. `nano/path.lean` is new; what it does was C in `start/boot.c`, after nano's.

Do not use commit a8627340: a test script had written planted mistakes into its `nano/dir.lean` and `nano/step.lean`. 83b9afb0 repairs it.

Used, not copied: Kraken, a model of x86-64, https://github.com/AeneasVerif/kraken at commit 120924f904a2c541a446c2cd898a24b44c0181a7, MIT License, Copyright (c) 2026 AeneasVerif. `code/x86.sh` reads it from a clone beside this repository, for theorem 6 and `trusted_screen`. So does nano's library about it (`Testing/x86/X86K` and `Testing/x86/Spec`, Apache-2.0, at cda6fcdf): imported when the proofs are checked, not copied.

Idea only: asm_extern, https://github.com/kim-em/asm_extern, Apache-2.0, Lean FRO, joins machine code to Lean and proves it with a tactic that executes blocks symbolically (`asm_exec`). `walk` in `proofs/Pieces.lean` does the same in a small way for our own instructions. We know of it by description; none of its code was read here or copied.

The port of a part of seL4 is on the branch `keep_round1_sel4-port`, with its own credits.
