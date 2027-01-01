# The sandbox in one statement, in plain words
The same in Lean: `level/One.lean` (`Believed`: what is assumed; `Promises`: what follows). *Proved*: by Lean, for the bytes that run. *Tested*: compared in QEMU, never on a real chip. *Believed*: from the manuals, and seen in QEMU only.

## What it promises
A command is a line such as `r:100-199 w:200-299 program`. Whatever bytes the program has, and whatever it does:

1. **Never.** No block of any disk changes that the limits on our disk do not allow, whoever asks. And our own code never does anything that is not foreseen. *Proved.*
2. **Typed.** From Enter until the prompt is back, only blocks change that were typed as `w:`. *Proved.*
3. **Blind.** A program learns nothing of a block that was not typed as `r:`: if only such blocks were different, each step would be the same. Left out: blocks 0 and 1 and the first partition, where the programs lie. *Proved.*
4. **Serves.** Each time a program comes back to us, it gets what it should. ***Not proved yet; the statement is there.***
   * read, allowed: the 512 bytes of the block are in its memory, and the answer is 0;
   * write, allowed: the block holds its bytes, no other block has changed, the answer is 0;
   * not allowed: an error, and nothing has changed;
   * print: 0. Flush: 0, or an error of the disk. Anything else: an error, and nothing has changed;
   * start: the new program runs, with its bytes, its input, its rights; or an error, if it may not;
   * exit or a fault: the prompt is back, or the program that started it goes on;
   * an interrupt: it goes on as it was.

   Other ends are allowed only if they really happened in this run: the time is over, Ctrl+C was pressed, the disk reported an error, the disk was pulled out, one of our programs had too little memory, or the processor reported an error.

Without the fourth, a system that refuses everything, or ends every program, would keep the first three. Neither keeps the fourth: *proved*.

## What is assumed
| | | |
|---|---|---|
| 1 | In ring 3 an instruction writes only where the page tables allow it, and cannot change them | believed of the processor; *proved* for the instructions that Kraken knows |
| 2 | Its addresses and flags have 64 bits | believed of the processor |
| 3 | Our own code runs as Kraken says | believed of the processor; compared with QEMU and partly with sail-x86 |
| 4 | The firmware does what UEFI says of each call, and nothing else to our memory and the disks | believed of the firmware; tested |
| 5 | The same machine does the same again (for 3, Blind, only) | believed of both; tested |
| 6 | around.S (155 instructions) hands the program over to the proved switch and takes it back | tested on our image, each line, on nine ways there and back; Lean has proved that the test asks exactly this |
| 7 | nano's compiler gives the six programs that are in the image | proved for `words`; the other five: run, the same bytes |
| 8 | At the start our memory, five registers and the tables are as entry.S leaves them | tested with every start |

*Proved*, and no longer assumed: that a process changes nothing outside of its own memory on the whole way into ring 3 and back, through the real bytes of way.S; and that the six texts mean what our Lean functions say.

There is a machine that meets all of this at once, and whose program does something (it writes a letter and asks): *proved*, but for what the compiler gives. So the assumptions do not contradict each other.

## What it does not say
* What the screen shows. Only tested.
* That Enter really starts the program: promise 4 begins when a program comes back for the first time.
* That a program does not see numbers of another one in the registers of x87, SSE and AVX. Only tested.
* That a flush with the answer 0 reached the disk. Only tested.
* How long anything takes; what a program learns from the time; hidden buffers of the processor.
* Anything if the firmware is malicious, or the power is cut in the middle of a block.
