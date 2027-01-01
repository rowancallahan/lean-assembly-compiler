<!-- SPDX-License-Identifier: GPL-2.0-only -->
# To check by hand
All of `way.S`: our whole code around ring 3, in order, one instruction a line. For each: does the manual (Intel SDM) say what stands here? Then tick the box. **The places are from memory; please correct them.** 2A to 2D are listed by the name of the instruction. All five parts are proved, if `Level.lean` and Kraken are right about each instruction; what is assumed besides stands in README.md under "To be believed".

**"proved" instead of a box**: this line says the same as sail-x86, a model of the processor that others have written from the manual (`sail/README.md`, with what is assumed). Nobody needs to compare it by hand, if that model is believed.

**SMAP and SMEP stay by hand:** no model that we have knows them. They are bits 21 and 20 of cr4 (3A 2.5, 5.6). `way.S` does not switch them on; `sandbox/ring.S` does, where the processor has them.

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
| ☐ | `wrmsr`, rcx = 0xC0000080, rdx = 0, rax = 0xD00 | EFER: 64-bit mode stays on, "not executable" counts, `syscall` is off | 2D WRMSR; 3A 2.2.1 |
| ☐ | `wrmsr`, rcx = 0x174, rax = 0 | `sysenter` is a fault | 2B SYSENTER |
| ☐ | `mov cr4, 0x24` | page tables of 8-byte entries; `rdtsc` is a fault in ring 3; all else off; global translations are forgotten | 3A 2.5 |
| ☐ | `mov cr0, 0x80010035` | protection, paging, WP on; x87 and MMX are a fault | 3A 2.5 |
| ☐ | `lea rax, [rdi-0x4000]`; `mov cr3, rax` | addresses mean what our page tables say; old translations are forgotten | 3A 2.5, 5.10.4 |
| ☐ | `ltr 0x28` | the task state is ours; the line is marked as busy | 2A LTR; 3A 8.2.4 |
| ☐ | `lldt 0` | there is no local table of segments | 2A LLDT |
| ☐ | `mov dr7, 0x400` | no breakpoints | 3B 18.2.4 |
| ☐ | `lea rdi, [r13]`; `jmp load` | on to the first program | |

**3. Down** (`load`). rdi = S - 176

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `mov rax, 0x1B`; `mov` ds, es, fs, gs, `eax` | our data segment, from address 0 on: nothing of the last program stays | 2B MOV; 3A 3.4.4 |
| ☐ | `lea rsp, [rdi]` | rsp leads to the saved registers | |
| ☐ | `pop` r15 r14 r13 r12 r11 r10 r9 r8 rdi rsi rbp rbx rdx rcx rax | each takes 8 bytes, rsp goes up by 8 | 2B POP |
| ☐ | `lea rsp, [rsp+16]` | over the number and the code | |
| proved | `iretq` | takes rip, cs, flags, rsp, ss from the stack; both segments are of ring 3; goes there | in the model sail-x86: `sail/Bridge.lean`, `iretq_agrees` |

**4. Up: what the processor does by itself** at trap n out of ring 3 (`trap` in `Level.lean`)

| ☐ | step | place |
|---|---|---|
| proved | takes gate n; for `int n` it must be open to ring 3, else fault 13 with code 8 n + 2 | 3A 7.12.1.2, 7.13 |
| proved | takes rsp from the task state, bytes 4 to 11, rounded down to a multiple of 16; out of ring 0 it stays on the stack that is there, rounded in the same way | 3A 7.14.2, 8.7 |
| proved | puts there ss, rsp, flags, cs, rip, and for 8, 10 to 14, 17, 21, 29, 30 a code | 3A 7.14.2, table 7-1 |
| proved | TF, IF, NT, RF, VM become 0; ss becomes 0; ring 0; goes on at the address in the gate | 3A 7.12.1.3, 7.14 |

All four in the model sail-x86: `sail/Whole.lean`, `trap_delivered`; a gate that is not open: `sail/Refuse.lean`, `refused_delivered`. By hand there remains: which numbers have a code. The model has it for 8, 10 to 14 and 17, not for 21, 29 and 30; these three can come only if CET or SEV is on, and both are off.

**5. Our first instructions**

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | for 2, 8 and 18: `hlt`; `jmp` back to it | the machine stops, for good; no `push` | 2A HLT |
| ☐ | for all others: `push 0` (not for the nine with a code), `push n`, `jmp save` | piece n, 16 bytes long: so each trap leaves the same picture | 2B PUSH |
| ☐ | `push` rax rcx rdx rbx rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 | all registers lie on our stack, 176 bytes in all | 2B PUSH |
