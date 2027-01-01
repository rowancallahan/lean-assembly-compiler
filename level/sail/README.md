<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Is our reading of the manual the same as sail-x86's?

sail-x86 is a large model of the processor, written from Intel's manual by somebody else. Here we prove what single instructions do in it. The aim: what the model proves need not be compared with the manual by hand in `../BYHAND.md`.

**Proved, for Intel and AMD:** `iretq` in ring 0: that it goes to ring 3, and every fault. A trap (`trap` in `Level.lean`), from any ring: that it lands in our code, and every way in which its gate is refused.

| Theorem | What it says |
|---|---|
| `iretq_agrees` (`Bridge.lean`) | If a state of `../Level.lean` and a state of the model show the same machine, and `Level.lean` says that `iretq` goes to a new state, then it goes in the model too, without a fault, and both show the same machine again. No register that is not named changes |
| `iretq_faults` (`Faults.lean`) | If `Level.lean` says that it is a fault, with a number and a code, then it is the same fault in the model, whatever ring it was to go to. By then nothing has changed but the stack pointer and the cache. That the processor puts the stack pointer back before it delivers the fault is not proved here |
| `both_go`, `both_fault` (`Both.lean`) | There are such machines: that of `../Example.lean`, and the same with a wrong code segment. So the two theorems are not empty |
| `trap_delivered` (`Whole.lean`) | Event `n` comes: a fault, `int n`, or an interrupt. If `Level.lean` says that it goes through, the whole delivery of the model (`deliver_exception`) ends without a fault, and both show the same machine: in ring 0, at the address in the gate, the five numbers and the code on the stack, and no other byte changed |
| `trap_refused`, `refused_delivered` (`Refuse.lean`) | If `Level.lean` says that the gate is refused with a fault, it is the same fault with the same code in the model. And this fault is then delivered in its turn: where `Level.lean` sends it. So `int n` with a closed gate comes up as fault 13 |
| `both_up`, `both_refused` (`BothUp.lean`) | From ring 3 in the machine of `../Example.lean`: `int 128` comes up at 0x4800; `int 13` as fault 13 at 0x40D0. So these theorems are not empty either |
| `cr3_forgets`, `cr4_forgets` (`Cr3.lean`) | `mov cr3` leaves no old page entry that could be used; switching PGE off in cr4 takes out the global ones too |
| `first_known` (`Clean.lean`) | **Our first instructions in their order**: `mov cr4` with PGE off, `mov cr0`, `mov cr3`, and whatever lies between, if it leaves no global entry and comes to the next of the three. Then no old page entry is left that could be used, whatever tables the firmware had |
| `keeps_translate` (`Clean.lean`) | As long as PGE is off, no address that goes through any page tables whatever makes a global entry |
| `cr0_agrees`, `cr3_agrees`, `cr4_agrees`, `wrmsr_agrees`, `lldt_agrees` (`Sets.lean`) | If `Level.lean` says that the instruction goes to a new state, so it is in the model. `cr4_agrees`: only without SMEP and SMAP, so not for our second `mov cr4`. `wrmsr`: for EFER and SYSENTER_CS. After `mov` to cr0, cr3 or cr4 six flags may be anything in the model; `Level.lean` leaves them as they were. Our code does not look at them before it loads new ones |
| `ltr_agrees` (`Busy.lean`) | The same for `ltr`, on Intel and AMD: the task state is loaded, and its line in the table is marked as busy |
| `seg_agrees` (`Load.lean`) | The same for `mov` to ds, es, fs, gs |
| `both_cr0`, `both_cr3`, `both_cr4`, `both_efer`, `both_sysenter`, `both_lldt`, `both_ltr`, `both_seg`, `both_first` (`First.lean`) | There are such machines for each of the theorems above: that of `../Example.lean`, with the three `mov` to control registers in its memory, which the model fetches from there. For `first_known` PGE is still on before |
| `iret_goes` (`Iret.lean`) | The same step, said in the words of the model alone |

**Only where `Level.lean` says "it goes":** for the instructions of the start and the segment loads, its faults are not compared; our code makes none.

**Not compared:** `lgdt`, `lidt`, `mov dr7`, `cli`, `hlt`; `iretq` that goes to ring 0, 1 or 2 (our code never does that), and all cases of which `Level.lean` says nothing (`unsaid`).

| File | What |
|---|---|
| `Runs.lean` | gives the model a state: all registers, and a byte at each real address |
| `Loop.lean`, `Read.lean` | its loops; reading 2 and 8 bytes |
| `Walk.lean`, `Translate.lean` | the page tables, four levels; the cache of old entries may be used, or not, at any moment |
| `Iret.lean` | the instruction |
| `Machine.lean` | a small machine for `iret_goes` |
| `Pages.lean` | the page tables of `Level.lean` and of the model lead to the same place |
| `Write.lean`, `Push.lean` | writing 8 bytes; a push in both; what is written outside of the page tables changes no walk |
| `Trap.lean`, `Up.lean` | the way up in the model; it is that of `Level.lean` |
| `Deliver.lean`, `Whole.lean`, `Refuse.lean`, `BothUp.lean` | what the model does around it; the whole trap; refusals; examples |
| `Start.lean`, `Clean.lean`, `Sets.lean` | the switches, and the cache behind them |
| `Task.lean`, `Busy.lean` | `ltr` in the model; the same in `Level.lean` |
| `Load.lean` | `mov` to a data segment, in both |
| `First.lean` | one byte of code is fetched; examples for the start and the segments |
| `Bridge.lean`, `Faults.lean`, `Both.lean` | the same machine in both; the step; the faults; examples |

## What is assumed
* All memory is plain memory: no read or write fails.
* The cache holds, of entries that may be used, only those that a walk would find now (`Known`). `mov cr3` makes this true, whatever was there before (`cr3_forgets` in `Cr3.lean`), if no usable entry is global. Switching PGE off in cr4 takes out all, global ones too (`cr4_forgets`), and as long as it is off none is made (`fill_global`). Put together in `first_known`. There we believe two things: if PGE was off when the firmware started us, it has left no global entry; and what lies between the three instructions leaves none (`Keeps`: proved for the page walk, which is the only thing in the model that makes entries; the whole of a step, with its look at interrupts, is not proved).
* The entries of the page tables are marked as used already, as in `Level.lean`. The stack and the table of segments lie at multiples of 8.
* For a trap: the table of gates begins at a multiple of 8, the task state 4 bytes before one (as nano's tool puts it; if not, the model reads in two halves, and we have not looked at that). The 48 bytes for the stack are not in the page tables (`good_away`: true for `Good` tables). No other delivery is under way: so not "a fault while a fault is being delivered", fault 8. No virtual machine.
* RF on the stack is 1 for most faults, whatever it was before (3B, 20.3.1.1). `Level.trap` takes the flags as they go to the stack; `armed` in `Whole.lean` puts RF in.
* For the faults: there is no local table of segments (`lldt` with 0, as our code does at the start).
* Pages of 1 GiB are known to the processor, no breakpoint is set (dr7 = 0x400), real addresses have at most 39 bits.
* `Shows` (`Bridge.lean`) says when the two states are the same machine: this definition must be read by hand. It leaves out `sysenter`, `ldt` and the registers of the program except rsp; that the last ones do not change is said separately.

## What the model leaves out
* **SMAP and SMEP**: its check of a page does not know them.
* Real addresses have 39 bits, a fixed number.
* It is a reading of the manual too, not the processor.

## What the comparison has found
An empty number 1, 2 or 3 in `ds`, `es`, `fs` or `gs` becomes 0 on the way to ring 3. `Level.lean` said that it stays. QEMU was never asked. Our code never does this: it loads 0x1B. `Level.lean` now says nothing about empty registers there.

Two more, from the trap. `Level.lean` let a trap put its numbers on a page that even ring 0 may not write; and it did not ask whether the stack pointer itself is canonical: one that is exactly 2^47 is fault 12 in the model, though all the bytes below it are good. Now `Level.lean` says nothing in both cases, and `Good` demands a stack that can be written and ends below 2^47. That nano's tool makes such a stack is proved (`tool_good`). Neither was possible with our tables.

A fourth, from `ltr`: `Level.lean` did not ask whether ring 0 may write the line that `ltr` marks. Now it does (`writable`), and that our start gives such a page is proved (`act_task`).

**A theorem that said almost nothing.** `first_known` asked, in its first form, that the code between the three instructions does its work whatever lies in the cache behind `mov cr4`, and did not tell it what is in cr4 then. No real code can do that: its next byte could come from anywhere. All checks were green. The search for an example machine has shown it; now the code between may count on what the model guarantees: the new number is in the register, and the cache holds nothing that was not there before.

One thing for the manual: in 3A, 7.14.1, its text says that a gate to a segment that is not 64-bit gives fault 13 with the number of the *gate*; `Level.lean` and the model give that of the *segment*. It cannot come with `Good` tables. A third model, compared with real processors, says the segment too (`../RATTLE.md`).

## Run it
`check.sh OUT`. About ten minutes. It builds the model from commit 95fb41a02 of this repository (branch `keep_round1_deps-sailx86`), for our version of Lean, and then our files.
