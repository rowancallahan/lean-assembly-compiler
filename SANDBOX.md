<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The sandbox: any machine code from the disk, with rights that are given to it
Separate from the trusted screen, where a file never runs: nothing of that one is changed or weakened. Rules: `spec/Sandbox.lean`; code: `sandbox/`.

You type `r:2 w:3 NAME WORDS`: NAME, a file on partition 1, runs in ring 3 with 64 MiB of its own; it may read the blocks of partition 2 and write those of 3 (`r:100-199`: blocks). Without `r:` and `w:` it may only print.
It asks with `int 0x80`, number in rax; answer in rax: 0 yes, 1 refused. All other registers stay.

| rax | |
|---|---|
| 0 | finish, status rdi (its low byte) |
| 1, 2 | read, write block rdi (512 bytes, counted from the start of the disk) to, from address rsi |
| 3 | print rsi bytes, at most 4096, at rdi |
| 4 | start another process: rdi points to 304 bytes: address and length of its code, of its input, how many spaces it may read, may write (at most 8), then 8 and 8 spaces, first block and count; numbers of 8 bytes. The starter waits; then rdx is the status, 256 if it was stopped. Four deep at most |

At the start: code at 0x80000000 (read only), input, rsi bytes, at rdi = 0x81000000 (read only), output 16 MiB at r8 = 0x82000000, work 44 MiB at rdx = 0x88000000, rsp its end. A jump to r15 prints the first rsi bytes at r8 and finishes with status rdi: so code made by nano runs as it is.

## Pieces
| there already | new |
|---|---|
| `start/entry.S`, the assembler in `start/base.lean` | `ring.S`: into ring 3 and back, the only new assembly |
| nano: `boxtables`, `boxgates` with their theorems, `fat`, its tools as programs | `base.lean`: does what records say, decides nothing |
| `box_safe`, `box_blind` about these tables | `sys.lean`: all decisions; `show.lean`, `words.lean`: text |

## Beside the firmware, whose drivers stay in use
* **Interrupts, timer.** In ring 3 our own gates are loaded. An interrupt of a device (32 and more, not 128) ends up in `sys`; it goes to the firmware as `int n` with the firmware's own tables, stack and gates: its handler runs as if the interrupt had come there, and tells the controller itself. So its clock, keyboard and disk go on, and we need no driver for a timer. A process cannot fake one: `int n` from ring 3 works for 128 only.
* **Page tables.** Three sets: the firmware's; ours (entry.S: the firmware's, and our window in place of the third gigabyte); one for each process: its four areas, and one page of 2 MiB, BOSS, for ring 0 only, with the gates and `ring.S`, at the same address in all three.
* **The firmware's memory.** All of ours comes from AllocatePages, so the firmware leaves it alone; no process sees any of the firmware's.
* **Time.** The processor's clock at each trap: 10 seconds for a command. Ctrl-C is looked for every 50 ms. Both need the firmware's timer interrupt to go on.
* **Switches.** Changed for good: no syscall, no sysenter, pages can be not executable. Only for ring 3: cr0, cr4 (no clock, SMEP, SMAP, UMIP), segments, gates. If the firmware uses a task state, PCID or five levels of tables, the machine stops at the start.
* **Which disk.** Only one whose first block begins with `SANDBOX DISK` (an old partition table, MBR, in the same block); two of them, or none: STOP. So no other disk is ever written.

## Proved (`./check.sh`), about the Lean source of `sys.lean`
* `Confined.lean`, about the rules alone: `never_written`, `nothing_leaks`.
* `Guarded.lean`: `only_with_a_right`: whatever the input of `sys` is, an order to write a block stands in its output only if the running process asked for this block and has the right to write it, by the table in the input. `reads`, `writes`, `starts`: if the addresses are good, a request is answered as `serve` does.
* Not yet: that the table in the input is the one that `sys` wrote before (the base keeps it), and that a process is given only the block that was read. So the chain from `serve` to the disk is not closed.

## Trusted, not proved
`ring.S`, `entry.S`, the firmware and its drivers, `base.lean` (a proof like that of the trusted screen's base is possible), that the processor walks page tables and uses gates as nano's `walk` and `call` say, and nano's compiler as in `ASSUMPTIONS.md`. Not looked at: leaks through time and caches, errors of the processor, devices that write to memory by themselves.

## Where the machine differs from the spec
* `start` is also refused if the process would be the fifth, or if its code or input is too long; `read`, `write` also if the address is not in the process's own memory.
* An error of the disk stops the machine, and so does one of the text output (seen in QEMU: a serial port that nobody reads). The spec has no such errors.
* Rights are checked against the size of the disk only when they are typed.

## Order
Done: programs run, read and write blocks, start others; hostile tests. The theorems about `sys` above. Next: the state between two runs of `sys` - the join with `box_safe`.

    nano/build.sh OUT ../nano; sandbox/build.sh OUT ../nano      # OUT/sandbox.efi
    sandbox/test.py OUT ../nano 120      # in QEMU, about 80 s: programs that want out, every edge of every check, and lists of requests made at random; every byte of the disk is compared after each program
    sandbox/faults.py OUT ../nano        # planted mistakes must be noticed
