# The sandbox in one statement, in plain words
The same in Lean: `level/One.lean` (`Believed`: what is assumed; `Promises`: what follows). *Proved*: by Lean, for the bytes that run. *Tested*: compared in QEMU, never on a real chip. *Believed*: from the manuals, and seen in QEMU only.

## What it promises
A command is a line such as `r:100-199 w:200-299 program`. Whatever bytes the program has, and whatever it does:

1. **Never.** No block of any disk changes that the limits on our disk do not allow, whoever asks. And our own code never does anything that is not foreseen. *Proved.*
2. **Typed.** From Enter until the prompt is back, only blocks change that were typed as `w:`. *Proved.*
3. **Blind.** A program learns nothing of a block that was not typed as `r:`: if only such blocks were different, each step would be the same. Left out: blocks 0 and 1 and the first partition, where the programs lie. *Proved.*
4. **Starts.** If the program that was typed is there (1 byte to 1 MiB, in the first directory of the first partition) and its rights lie within the limits, then it begins: with the bytes of its file, with the words of the line, with these rights, with its 200 units of time still to begin, and **with 0 everywhere else**: in all of its 64 MiB and in all registers, but for those that say where its memory lies. So it finds nothing of a program before it. If not, then for one of these reasons, and the disk is as it was: the way to its file is too long (1938 sectors or more must be read; that depends on the disk alone); or one of the last three ends under 5. *Proved for the machine (Begins.lean).*
5. **Serves.** Each time a program comes back to us, it gets what it should; its time counts from its first request or interrupt on, and the unit of time does not change meanwhile; and whichever program then goes on comes back to us, too. A program that waits for a key (only with `keys:`, typed or given to it by its parent) gets one that the firmware has reported, never Ctrl+C, or hears that the time has passed after that many pauses and a look that found none; then its time begins anew. *Proved for the machine (Serves.lean; what each round of `sys` does: `Deal.rounds`, proofs/Deals.lean).*
   * read, allowed: the 512 bytes of the block are in its memory, and the answer is 0;
   * write, allowed: the block holds its bytes, no other block has changed, the answer is 0;
   * not allowed: an error, and nothing has changed;
   * print: 0. Flush: 0, or an error of the disk. Anything else: an error, and nothing has changed;
   * start: the new program begins as in 4, with the bytes, the input and the rights that were asked for; or an error, if it may not;
   * exit or a fault: the prompt is back, or the program that started it goes on;
   * an interrupt: it goes on as it was.

   Other ends are allowed only if they really happened in this run: the time is over, Ctrl+C was pressed, the disk reported an error, the disk was pulled out, or one of nano's programs had too little memory. A mistake of our own code is no excuse: it is proved that `sys` only ever sees traps out of ring 3.

6. **Stands.** Promises 2 to 5 speak of a moment at which a round of `sys` begins. There always is one: in every run the first round begins, with the disks as they were; and after each round the next one, which is what the orders of `sys` make of the round before. So it goes on for ever, or the machine stops. In all of them but the first the unit of time is the same number, the one that the base has counted at the start. If it stops in a round, then for one of these reasons: the disk reported an error or is gone; a program of nano had too little memory; one of the two that check the page tables and the gates at the start says no; or `sys` itself gives up, for example because it finds no disk of ours. If it stops before the first round, then because of an answer at the start: the firmware gave no memory below 2 GiB, no list of the disks or more than 600, did not say what a disk can do, or did not wait; or the processor lacks something that we need; or the program for `sys` gave up on its first input. And each key at which `sys` looks is one that the firmware has reported since the round before; the typed line is made of these keys. *Proved for the machine (Stood.lean; the line: `keys_line`, proofs/Keyed.lean).*

Without 4 and 5, a system that never starts a program, or refuses everything, or ends every program, would keep the first three. None of them keeps all six, nor does one that leaves something of an earlier program in memory or in a register, nor one that hangs after its first answer, nor one that stops as if a program had had too little memory when none had, nor one whose loop runs on with something else than what `sys` ordered, nor one that halts at its first instruction, nor one that types by itself: *proved*.

## What is assumed
| | | | how one would notice if it were false |
|---|---|---|---|
| 1 | In ring 3 an instruction writes only where the page tables allow it, and cannot change them | believed of the processor; *proved* for the instructions that Kraken knows | a program changes a block or memory that is not its own: the hostile programs, 3200 random ones |
| 2 | Its addresses and flags have 64 bits | believed of the processor | there is no processor without it |
| 3 | Our own code runs as Kraken says | believed of the processor; compared with QEMU and partly with sail-x86 | our own code goes another way than Kraken: `obey.py` stops at the first record |
| 4 | The firmware does what UEFI says of each call, and nothing else to our memory and the disks | believed of the firmware; tested | other bytes of our memory or of a disk change: `obey.py` compares them after each record |
| 5 | The same machine does the same again (for 3, Blind, only) | believed of both; tested | another output for the same input: `twin.py` |
| 6 | around.S (155 instructions) hands the program over to the proved switch and takes it back | tested on our image, each line, on nine ways there and back; Lean has proved that the test asks exactly this | a line of `real_assumed.sh` says no |
| 7 | nano's compiler gives the six programs that are in the image | run for all six, the same bytes; a release is to be signed later. For `words` this line is proved, too. For `words`, `boxgates`, `boxtables`, `fat` and `show` there are proofs from the tree of the program on (texts/made/TREE.md; branch keep_round1_sixtexts, b996b0317); by the owner's decision they are not put together with this line | `made.sh` finds another byte |
| 8 | At the start our memory, five registers and the tables are as entry.S leaves them | tested with every start | nothing starts, or it says STOP |
| 9 | The firmware comes back from each call; each program comes back to us by itself, or the clock takes it back (`Unending`; for 4, 5 and 6 only) | believed of both; tested | a program that runs for ever: the prompt does not come back after ten seconds |

*Proved*, and no longer assumed: that a process changes nothing outside of its own memory on the whole way into ring 3 and back, through the real bytes of way.S; and that the six texts mean what our Lean functions say.

There is a machine that meets all of this at once, and whose program does something (it writes a letter and asks): *proved*, but for what the compiler gives. So the assumptions do not contradict each other.

And there is **one whole run of such a machine, from its first instruction on** (`whole_run`, level/Whole1.lean; the program and what it gets: `Whole`, Story.lean): `r:2 w:2 S a x` and Enter are typed, key by key; the program `S`, 36 bytes, begins; it reads block 2568, which lies in partition 2, and gets its 512 bytes, all 0x37; it asks for block 0 and gets -13, and no byte of its memory has changed; it ends, the prompt is back, and no disk has changed. *Proved*, with one way out left open: at some step one of nano's programs gives up. The example machine is a simple one: its processor knows the moves and the request of this program, its clock always shows 1, its firmware has one disk of 3000 blocks that never fails.

## What it does not say
* Promises 4, 5 and 6 speak of runs without an end (line 9 of the table). That our own code never comes to a place where it has no next step is promise 1 ("never"), not these three.
* That every key that was pressed is looked at, and that the firmware reports the keys that a person pressed. Said is only: none is invented. That the line is made of the keys is a theorem about the rounds of `sys` (`keys_line`), not a line of `Promises`.
* That nano's programs never give up (too little memory, or a list too long for them). In the whole run above this is left open.
* What the screen shows. Only tested.
* After an error of the hardware (or an NMI) in the middle of our own code the machine halts, and only the power switch helps. That is proved; no promise speaks of what comes then.
* That a flush fails only if the disk does: it may say "error of the disk" without one (tested that it does not).
* That a program does not see numbers of another one in the registers of x87, SSE and AVX. Only tested.
* That a flush with the answer 0 reached the disk. Only tested.
* That the unit of time is the right one: the base counts the ticks of the clock while the firmware says that it waits 50 ms. (That no round changes it is said, in promise 6.) How long anything takes; what a program learns from the time; hidden buffers of the processor.
* Anything if the firmware is malicious, or the power is cut in the middle of a block.
