<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Is our reading of the manual the same as sail-x86's?

sail-x86 is a large model of the processor, written from Intel's manual by somebody else. Here we prove what single instructions do in it. The aim: what the model proves need not be compared with the manual by hand in `../BYHAND.md`.

**Proved so far: `iretq` from ring 0 to ring 3** (`Iret.lean`, `iret_goes`), for Intel and AMD. If our tables are in place, the stack holds the five numbers and `ds es fs gs` name lines for ring 3, then `iretq` goes through without a fault. Afterwards the machine has the new place, stack, segments and flags. Memory and all other registers stay the same, but for the model's own cache of page entries.

**Not proved yet:** that `iretq` in `../Level.lean` says the same. The two are still two statements that one has to compare. Faults are not covered either.

| File | What |
|---|---|
| `Runs.lean` | gives the model a state: all registers, and a byte at each real address |
| `Loop.lean`, `Read.lean` | its loops; reading 2 and 8 bytes |
| `Walk.lean`, `Translate.lean` | the page tables, four levels; the cache of old entries may be used, or not, at any moment |
| `Iret.lean` | the instruction |

## What is assumed
* All memory is plain memory: no read or write fails.
* The cache holds only entries that a walk would find now (`Known`). Loading cr3 must make this true; that is not proved yet.
* The entries of the page tables are marked as used already, as in `Level.lean`. The stack and the table of segments lie at multiples of 8.
* No concrete machine has been shown yet for which all conditions hold together.

## What the model leaves out
* **SMAP and SMEP**: its check of a page does not know them.
* Real addresses have 39 bits, a fixed number.
* It is a reading of the manual too, not the processor.

## What the comparison has found
An empty number 1, 2 or 3 in `ds`, `es`, `fs` or `gs` becomes 0 on the way to ring 3. `Level.lean` said that it stays. QEMU was never asked. Our code never does this: it loads 0x1B. `Level.lean` now says nothing about empty registers there.

## Run it
`check.sh OUT origin/keep_round1_deps-sailx86 LEANSAIL`, where LEANSAIL is a checkout of lean-sail at v10. About two minutes. It makes a copy of the model for our version of Lean; the two changes stand at the top of the script.
