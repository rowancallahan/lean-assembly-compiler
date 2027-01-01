<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Is our reading of the manual the same as sail-x86's?

sail-x86 is a large model of the processor, written from Intel's manual by somebody else. Here we prove what single instructions do in it. The aim: what the model proves need not be compared with the manual by hand in `../BYHAND.md`.

**Proved: `iretq` in ring 0**, for Intel and AMD: that it goes to ring 3, and every fault.

| Theorem | What it says |
|---|---|
| `iretq_agrees` (`Bridge.lean`) | If a state of `../Level.lean` and a state of the model show the same machine, and `Level.lean` says that `iretq` goes to a new state, then it goes in the model too, without a fault, and both show the same machine again. No register that is not named changes |
| `iretq_faults` (`Faults.lean`) | If `Level.lean` says that it is a fault, with a number and a code, then it is the same fault in the model, whatever ring it was to go to. By then nothing has changed but the stack pointer and the cache. That the processor puts the stack pointer back is part of the delivery of the fault, and is not proved here |
| `both_go`, `both_fault` (`Both.lean`) | There are such machines: that of `../Example.lean`, and the same with a wrong code segment. So the two theorems are not empty |
| `iret_goes` (`Iret.lean`) | The same step, said in the words of the model alone |

**Not compared:** `iretq` that goes to ring 0, 1 or 2 (our code never does that), and all cases of which `Level.lean` says nothing (`unsaid`).

| File | What |
|---|---|
| `Runs.lean` | gives the model a state: all registers, and a byte at each real address |
| `Loop.lean`, `Read.lean` | its loops; reading 2 and 8 bytes |
| `Walk.lean`, `Translate.lean` | the page tables, four levels; the cache of old entries may be used, or not, at any moment |
| `Iret.lean` | the instruction |
| `Machine.lean` | a small machine for `iret_goes` |
| `Pages.lean` | the page tables of `Level.lean` and of the model lead to the same place |
| `Bridge.lean`, `Faults.lean`, `Both.lean` | the same machine in both; the step; the faults; examples |

## What is assumed
* All memory is plain memory: no read or write fails.
* The cache holds, of entries that may be used, only those that a walk would find now (`Known`). `mov cr3` makes this true, whatever was there before (`cr3_forgets` in `Cr3.lean`), if no usable entry is global. Switching PGE off in cr4 takes out all, global ones too (`cr4_forgets`), and as long as it is off none is made (`fill_global`). Not put together: that our first instructions in this order lead there. If PGE was off when the firmware started us, we believe that the firmware has left no global entry.
* The entries of the page tables are marked as used already, as in `Level.lean`. The stack and the table of segments lie at multiples of 8.
* For the faults: there is no local table of segments (`lldt` with 0, as our code does at the start).
* Pages of 1 GiB are known to the processor, no breakpoint is set (dr7 = 0x400), real addresses have at most 39 bits.
* `Shows` (`Bridge.lean`) says when the two states are the same machine: this definition must be read by hand. It leaves out `sysenter`, `ldt` and the registers of the program except rsp; that the last ones do not change is said separately.

## What the model leaves out
* **SMAP and SMEP**: its check of a page does not know them.
* Real addresses have 39 bits, a fixed number.
* It is a reading of the manual too, not the processor.

## What the comparison has found
An empty number 1, 2 or 3 in `ds`, `es`, `fs` or `gs` becomes 0 on the way to ring 3. `Level.lean` said that it stays. QEMU was never asked. Our code never does this: it loads 0x1B. `Level.lean` now says nothing about empty registers there.

## Run it
`check.sh OUT`. About two minutes. It builds the model from commit 95fb41a02 of this repository (branch `keep_round1_deps-sailx86`), for our version of Lean, and then our files.
