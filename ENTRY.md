<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The 26 instructions of `start/entry.S`
All other machine code of the trusted screen is written by Lean. These 26 are in assembly because the model of the processor (Kraken) has no words for most of them. Nothing about them is proved; tests compare them with QEMU (`test/entry.py`, `test/gate.py`). Of the Lean code that runs between them, `prep`, it is proved on Kraken's model that the tables, the copy of the gate, the image and the registers are as they should be (`code/Start86.lean`).

**Words.** *Register*: one of 16 places in the processor for a number: rax, rbx, .. r15; rsp points to the stack. *cr3, cr4*: control registers; they change how the processor works. *Page tables*: lists in memory which say what lies behind each address; cr3 says where they begin. Two sets are used: the firmware's, and ours. Ours show the same as the firmware's, but for the gigabyte from 0x80000000 on: there 0x80000000 to 0x9FFFFFFF is our own memory, the *window*, and 0xA0000000 to 0xBFFFFFFF shows nothing. What the firmware has in that gigabyte is hidden as long as ours are used. *Interrupt*: something outside (a clock, a key) makes the processor leave what it does and run a *handler*; the *IDT* is the list of handlers.

## 1. The entry, once
The firmware has loaded our file and jumps to the first instruction, with the address of its *system table* in rdx.

| | instruction | what it does | why | without it, or elsewhere |
|---|---|---|---|---|
| 1 | `sub rsp, 88` | takes 88 bytes of the stack | functions of the firmware want rsp to be a multiple of 16 when they are called; here it is 8 more than one, and 88 makes it one. The room: 32 bytes that they may use themselves, their fifth argument at 32, and at 64 the number that AllocatePages reads and answers | they would write over what is not ours, or stop at a badly placed stack |
| 2 | `mov r13, rdx` | keeps the system table | it leads to all functions of the firmware | the next `cpuid` destroys rdx: it has to be before it |
| 3 | `mov eax, 1` | asks for page 1 of the processor's description | `cpuid` reads its question there | another page: numbers with another meaning |
| 4 | `cpuid` | the processor says what it can | nano's programs need XSAVE and AVX; Lean code looks at the answer | on a processor without them 24 or 25 would fail. The firmware's list of handlers is still in use there: its handler prints numbers and stands still, instead of `STOP: start` |
| 5 | `mov rbp, cr4` | reads the switches in cr4 | Lean code stops at five levels of tables, at PCID and at CET (shadow stacks, which know nothing of our jumps), and works out the new value | tables of another kind would be read wrongly |
| 6 | `mov rdi, cr3` | reads where the firmware's tables are | ours are a copy with one change; the gate needs both. Lean code stops if the address, or the one in the first entry, has one of the bits 46 to 51: no memory lies so high, so it is the mark of encrypted memory (SEV), which our own entries would lack | there would be no way back into the firmware |
| 7 | `lea rbx, [rip + prep]` | the address of the Lean code behind | the firmware loads us anywhere, so the code has to be told where it is | it would copy the image from a wrong place |
| 8 | `jmp rbx` | goes there | from here Lean code works: it checks the processor, takes 514 MiB of memory below 2 GiB, makes the tables, copies the gate and the image | |

## 2. Two instructions with which that Lean code calls the firmware

| | instruction | what it does | why | without it, or elsewhere |
|---|---|---|---|---|
| 9 | `call rax` | calls the function whose address is in rax | the model has no word for a call of code that it does not know | |
| 10 | `jmp r15` | goes on where r15 says | functions of the firmware leave r15 as it was; that is their convention | trusted: a firmware that breaks it sends us anywhere |

It is used for two functions: AllocatePages, and, if something is not as wanted, the one that writes `STOP: start`.

## 3. The gate, each time the base wants something of the firmware
The base runs in the window with our tables, no interrupts and no handlers. The firmware wants its own tables, its stack, its handlers, and interrupts. The gate changes from one to the other and back. It is a copy below 2 GiB, a place that both sets of tables show alike: otherwise the next instruction after a change of tables would be gone.

| | instruction | what it does | why | without it, or elsewhere |
|---|---|---|---|---|
| 11 | `mov rbx, [theirs]` | fetches the firmware's cr3 | cr3 can only be loaded from a register | |
| 12 | `mov cr3, rbx` | from now on the firmware's tables | its things may lie where our window hides them. **No old translation survives:** processors may keep *global* pages when cr3 changes; that is why PGE in cr4 is off (24) | the firmware would find our memory in place of its own |
| 13 | `lidt [idt]` | the firmware's list of handlers | its clock must run, WaitForEvent waits for it. Behind 12: before it the list may not be visible | the first interrupt after 16 finds nothing: a reset |
| 14 | `mov rsp, [stack]` | the firmware's stack | ours is in the window, which is not visible now | the call would write to memory that is not ours |
| 15 | `mov [rsp + 32], r10` | the fifth argument to its place | the convention: four in registers, the fifth on the stack. Behind 14: the place is on this stack | ReadBlocks would write a sector to a chance address |
| 16 | `sti` | interrupts on | the firmware expects it. Last of all: an interrupt before 12 to 14 would meet half a change | keys would never come |
| 17 | `call rax` | the function runs | | |
| 18 | `cli` | interrupts off. First of all | from here on nothing may run but us, until the next call | a handler of the firmware would run under our tables, where its memory may be hidden |
| 19 | `lidt [none]` | an empty list of handlers | some interrupts cannot be turned off (NMI: faulty memory, a watchdog). With an empty list the processor gives up ("shutdown"), and the board then resets the machine. Before 21: when our tables show the window, the firmware's list may lie behind it | the processor could take bytes of ours, perhaps from a disk, for a handler |
| 20 | `mov rbx, [ours]` | fetches our cr3 | as 11 | |
| 21 | `mov cr3, rbx` | from now on our tables: the window is there | the base and all its memory lie in it | the jump would lead into other memory |
| 22 | `jmp r15` | back to the base | the base has put there where it goes on | |

## 4. Between 1 and 3, once
When the tables are ready, the Lean code jumps to 23, in the copy of the gate; 26 leads to 18, and from there into the base.

| | instruction | what it does | why | without it, or elsewhere |
|---|---|---|---|---|
| 23 | `sidt [idt]` | writes down where the firmware's list of handlers is | 13 needs it. Before 19, which replaces it | a reset at the first call |
| 24 | `mov cr4, rbp` | OSXSAVE on, PGE off | OSXSAVE allows 25. PGE off: the processor forgets all pages that it had kept, also the global ones. Before the first change of cr3, 21 | without OSXSAVE 25 fails, and the firmware's handler prints numbers and stands still; with PGE the window could show the firmware's memory |
| 25 | `xsetbv` | allows AVX | nano's programs divide with instructions of AVX | the first such instruction ends in a reset: by then the list of handlers is empty |
| 26 | `jmp begin` | to 18 | | |

## What we trust here
- That the processor does with these instructions what its manual says, and reads page tables as described there. QEMU agrees; a real machine has not been tried.
- That the functions of the firmware keep the registers that their convention names. `prep` relies on rbx, rbp, rdi, rsi, r13, r15 and rsp, the base on r15 alone. Neither has an instruction that depends on the direction flag.
- That the firmware does not, later, change its cr3 or its list of handlers: 11 and 13 use what was written down at the start.
- That it does not turn PGE, PCID, five levels or CET on, clear OSXSAVE, or change what 25 has allowed, and leave it so.
- That bits 46 to 51 tell encrypted memory. There is no machine here to try it on; the test changes the number that was read.
