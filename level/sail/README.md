<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Is our reading of the manual the same as sail-x86's?

sail-x86 is a large model of the processor, written from Intel's manual by somebody else. Here we prove what single instructions do in it. The aim: what the model proves need not be compared with the manual by hand in `../BYHAND.md`.

**Proved: `iretq` from ring 0 to ring 3**, for Intel and AMD.

| Theorem | What it says |
|---|---|
| `iretq_agrees` (`Bridge.lean`) | If a state of `../Level.lean` and a state of the model show the same machine, and `Level.lean` says that `iretq` goes to a new state, then it goes in the model too, without a fault, and both show the same machine again. No register that is not named changes |
| `both_go` (`Both.lean`) | There is such a machine: that of `../Example.lean`. So the theorem above is not empty |
| `iret_goes` (`Iret.lean`) | The same step, said in the words of the model alone |

**Not proved yet:** the faults. Where `Level.lean` says "fault", nobody has compared it with the model. Where it says nothing (`unsaid`), there is nothing to compare.

| File | What |
|---|---|
| `Runs.lean` | gives the model a state: all registers, and a byte at each real address |
| `Loop.lean`, `Read.lean` | its loops; reading 2 and 8 bytes |
| `Walk.lean`, `Translate.lean` | the page tables, four levels; the cache of old entries may be used, or not, at any moment |
| `Iret.lean` | the instruction |
| `Machine.lean` | a small machine for `iret_goes` |
| `Pages.lean` | the page tables of `Level.lean` and of the model lead to the same place |
| `Bridge.lean`, `Both.lean` | the same machine in both; the step |

## What is assumed
* All memory is plain memory: no read or write fails.
* The cache holds only entries that a walk would find now (`Known`). Loading cr3 must make this true; that is not proved yet.
* The entries of the page tables are marked as used already, as in `Level.lean`. The stack and the table of segments lie at multiples of 8.
* Pages of 1 GiB are known to the processor, no breakpoint is set (dr7 = 0x400), real addresses have at most 39 bits.
* `Shows` (`Bridge.lean`) says when the two states are the same machine: this definition must be read by hand. It leaves out `sysenter`, `ldt` and the registers of the program except rsp; that the last ones do not change is said separately.

## What the model leaves out
* **SMAP and SMEP**: its check of a page does not know them.
* Real addresses have 39 bits, a fixed number.
* It is a reading of the manual too, not the processor.

## What the comparison has found
An empty number 1, 2 or 3 in `ds`, `es`, `fs` or `gs` becomes 0 on the way to ring 3. `Level.lean` said that it stays. QEMU was never asked. Our code never does this: it loads 0x1B. `Level.lean` now says nothing about empty registers there.

## Run it
`check.sh OUT origin/keep_round1_deps-sailx86 LEANSAIL`, where LEANSAIL is a checkout of lean-sail at v10. About two minutes. It makes a copy of the model for our version of Lean; the two changes stand at the top of the script.
