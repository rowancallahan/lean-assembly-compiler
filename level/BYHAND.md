<!-- SPDX-License-Identifier: GPL-2.0-only -->
# To check by hand
## What is still to read: 11 places in the manual, and 22 lines of Lean
Pages are those of Intel's manual, edition 093: I have looked up where each thing stands. Whether it says what stands here is for you to check. Everything else in the long list below is either proved against the model sail-x86, or an ordinary instruction (`mov`, `or`, `cmp`, `push`, `pop`, `lea`, a jump) that Kraken's model knows.

| ☐ | what must be true | page |
|---|---|---|
| ☐ | cr4 = 0x24, later one of the 16 numbers `cr4s`: PAE (bit 5) on; TSD (bit 2) on, so `rdtsc` is a fault in ring 3; bits 9, 10, 18 for SSE and AVX; as the processor has them: 6 machine checks, 11 UMIP, 20 SMEP, 21 SMAP, see below; all others off | 3A 2-19 to 2-21 |
| ☐ | cr0 = 0x80010033: PG, WP, NE, ET, MP, PE | 3A 2-16 to 2-18 |
| ☐ | EFER = 0xD00: bits 8 and 10 long mode, 11 "not executable"; bit 0 off, so `syscall` is a fault | 3A 2-9; 2B 4-699 |
| ☐ | IA32_SYSENTER_CS = 0: `sysenter` is a fault; its number is 0x174 | 2B 4-702 |
| ☐ | `lgdt`, `lidt`: 2 bytes for the last byte, then 8 for the address | 2A 3-553; 3A 3-14, 7-10 |
| ☐ | dr7 = 0x400: no breakpoint is on; it is the value after a reset | 3B 20-5; 3A 12-3 |
| ☐ | `cli`, and `hlt` with interrupts off | 2A 3-148, 3-439 |
| ☐ | bit 40 of a line: "accessed"; the processor sets it if it is 0 | 3A 3-12 |
| ☐ | bits 5 and 6 of a page entry: "accessed", "dirty"; the processor sets them if they are 0 | 3A 5-39 |
| ☐ | which numbers put a code on the stack: 8, 10 to 14, 17, 21 | 3A 7-2, 7-3 |
| ☐ | SMEP and SMAP, bits 20 and 21 of cr4: what ring 0 may no longer do. Only this: they add faults where ring 0 uses a page of ring 3, and nowhere else. Our code never does (`own_pages`, proved), so they never stop it. Proved for a second model, not for sail-x86 (`RATTLE.md`) | 3A 2-19, 5-33 |

**And 22 lines of Lean:** `FlagsAre`, `SegIs` and `Shows` in `sail/Bridge.lean`. They say when a state of `Level.lean` and a state of the model are the same machine. If they were wrong, the proofs about the model would speak of another machine.

**Not in any line:** that the model itself is right. How its authors have checked it we do not know; we have not compared it with a processor.

## All of our code, line by line
All of `way.S`: our whole code around ring 3, in order, one instruction a line. For each: does the manual (Intel SDM) say what stands here? Then tick the box. **The places in this long list are from memory, but for the task state and dr7; the short list above is looked up.** In part 2 "proved" means that the instruction changes the machine as `Level.lean` says (`sail/Sets.lean`, `sail/Busy.lean`, `sail/Load.lean`); what the bits of cr0, cr4 and EFER are for is still in the short list. 2A to 2D are listed by the name of the instruction. All five parts are proved, if `Level.lean` and Kraken are right about each instruction; what is assumed besides stands in README.md under "To be believed".

**"proved" instead of a box**: this line says the same as sail-x86, a model of the processor that others have written from the manual (`sail/README.md`, with what is assumed). Nobody needs to compare it by hand, if that model is believed.

**SMAP and SMEP:** sail-x86 does not know them. Another model does, and what they do is proved there (`RATTLE.md`). They are bits 21 and 20 of cr4 (3A 2.5, 5.6). `way.S` switches them on in its second `mov cr4`; a processor that does not have them gives fault 13 there.

**An NMI stops the machine, whenever it comes**, in our code or in a program.

S is the end of our stack. A stopped program lies in the 176 bytes below it.

**1. The marks.** At the start rdi leads to the page tables, rsi to the segments, rbx to two pointers, r13 to the first program

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `cli` | no interrupts from devices from now on | 2A CLI |
| ☐ | `mov rdx, 0x60`; `mov rcx, 0`; `lea r8, [rdi+0x4000]` | the two marks; nothing; the end of the tables | 3A 5.8 |
| ☐ | `mov rax, [rdi]`; `cmp rax, rcx`; `je` two lines on | an entry that is 0 stays 0 | |
| ☐ | `or rax, rdx`; `mov [rdi], rax` | "accessed" (bit 5) and "dirty" (bit 6) are set | 3A 5.8 |
| ☐ | `lea rdi, [rdi+8]`; `cmp rdi, r8`; `jne` to the third line | the next of 2048 entries | |
| ☐ | `mov rdx, 1<<40`; for 8, 16, 24, 32: `mov rax, [rsi+..]`; `or rax, rdx`; `mov [rsi+..], rax` | "accessed" in the four segments | 3A 3.4.5.1 |

**2. Once**

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `lgdt [rbx]` | the table of segments is ours: address and last byte, 55 | 2A LGDT; 3A 3.5.1 |
| ☐ | `lidt [rbx+16]` | the table of gates is ours: address and last byte, 4095 | 2A LIDT; 3A 7.10 |
| proved | `wrmsr`, rcx = 0xC0000080, rdx = 0, rax = 0xD00 | EFER: 64-bit mode stays on, "not executable" counts, `syscall` is off | 2D WRMSR; 3A 2.2.1 |
| proved | `wrmsr`, rcx = 0x174, rax = 0 | `sysenter` is a fault | 2B SYSENTER |
| proved | `mov cr4, 0x24` | page tables of 8-byte entries; `rdtsc` is a fault in ring 3; all else off; global translations are forgotten | 3A 2.5 |
| proved | `mov cr0, 0x80010033` | protection, paging, WP on; x87, SSE and AVX run | 3A 2.5 |
| proved | `lea rax, [rdi-0x4000]`; `mov cr3, rax` | addresses mean what our page tables say; old translations are forgotten | 3A 2.5, 5.10.4 |
| ☐ | `lea rax, [r14]`, `mov cr4, rax` | the same as before, and SSE, AVX, UMIP; SMEP, SMAP: ring 0 may not run or touch a page of ring 3. sail-x86 has no SMEP, so this line is not proved there; on rattle's model it is tested | 3A 2.5, 5.6 |
| proved | `ltr 0x28` | the task state is ours; the line is marked as busy | 2A LTR; 3A 10.2.4 |
| proved | `lldt 0` | there is no local table of segments | 2A LLDT |
| ☐ | `mov dr7, 0x400` | no breakpoints | 3B 20.2.4 |
| ☐ | `lea rdi, [r13]`; `jmp load` | on to the first program | |

**3. Down** (`load`). rdi = S - 176

| ☐ | instruction | what it does | place |
|---|---|---|---|
| proved | `mov rax, 0x1B`; `mov` ds, es, fs, gs, `eax` | our data segment, from address 0 on: nothing of the last program stays | 2B MOV; 3A 3.4.4 |
| ☐ | `lea rsp, [rdi]` | rsp leads to the saved registers | |
| ☐ | `pop` r15 r14 r13 r12 r11 r10 r9 r8 rdi rsi rbp rbx rdx rcx rax | each takes 8 bytes, rsp goes up by 8 | 2B POP |
| ☐ | `lea rsp, [rsp+16]` | over the number and the code | |
| proved | `iretq` | takes rip, cs, flags, rsp, ss from the stack; both segments are of ring 3; goes there | in the model sail-x86: `sail/Bridge.lean`, `iretq_agrees` |

**4. Up: what the processor does by itself** at trap n out of ring 3 (`trap` in `Level.lean`)

| ☐ | step | place |
|---|---|---|
| proved | takes gate n; for `int n` it must be open to ring 3, else fault 13 with code 8 n + 2 | 3A 7.12.1.2, 7.13 |
| proved | takes rsp from the task state, bytes 4 to 11, rounded down to a multiple of 16; out of ring 0 it stays on the stack that is there, rounded in the same way | 3A 7.14.2, 10.7 |
| proved | puts there ss, rsp, flags, cs, rip, and for 8, 10 to 14, 17, 21, 29, 30 a code | 3A 7.14.2, table 7-1 |
| proved | TF, IF, NT, RF, VM become 0; ss becomes 0; ring 0; goes on at the address in the gate | 3A 7.12.1.3, 7.14 |

All four in the model sail-x86: `sail/Whole.lean`, `trap_delivered`; a gate that is not open: `sail/Refuse.lean`, `refused_delivered`. By hand there remains: which numbers have a code. The model has it for 8, 10 to 14 and 17, not for 21, 29 and 30; these three can come only if CET or SEV is on, and both are off.

**5. Our first instructions**

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | for 2, 8 and 18: `hlt`; `jmp` back to it | the machine stops, for good; no `push` | 2A HLT |
| ☐ | for all others: `push 0` (not for the nine with a code), `push n`, `jmp save` | piece n, 16 bytes long: so each trap leaves the same picture | 2B PUSH |
| ☐ | `push` rax rcx rdx rbx rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 | all registers lie on our stack, 176 bytes in all | 2B PUSH |
