<!-- SPDX-License-Identifier: GPL-2.0-only -->
# To check by hand
Our whole code around ring 3, in order, one instruction a line. For each: does the manual (Intel SDM) say what stands here? Then tick the box. **The places are from memory; please correct them.** 2A to 2D are listed by the name of the instruction. Part 1 lies in `min.S` and has no proof yet; parts 2 to 5 are in `way.S` and proved, if what stands here and in `Level.lean` is right.

**1. Once, at the start** (ring 0, 64-bit mode, addresses lead to themselves)

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `cli` | no interrupts from devices from now on (an NMI still comes) | 2A CLI |
| ☐ | `lgdt [gdtr]` | the table of segments is ours: address and last byte, 55 | 2A LGDT; 3A 3.5.1 |
| ☐ | `lidt [idtr]` | the table of gates is ours: address and last byte, 4095 | 2A LIDT; 3A 7.10 |
| ☐ | `wrmsr`, ecx = 0xC0000080, edx:eax = 0xD00 | EFER: 64-bit mode stays on, "not executable" counts, `syscall` is off | 2D WRMSR; 3A 2.2.1 |
| ☐ | `wrmsr`, ecx = 0x174, edx:eax = 0 | `sysenter` is a fault | 2B SYSENTER |
| ☐ | `mov cr4, 0x24` | page tables of 8-byte entries; `rdtsc` is a fault in ring 3; all else off | 3A 2.5 |
| ☐ | `mov cr0, 0x80010035` | protection, paging, WP on; x87 and MMX are a fault | 3A 2.5 |
| ☐ | `mov cr3, tables` | addresses mean what our page tables say; old translations are forgotten | 3A 2.5, 5.10.4 |
| ☐ | `ltr 0x28` | the task state is ours; the line is marked as busy | 2A LTR; 3A 8.2.4 |
| ☐ | `lldt 0` | there is no local table of segments | 2A LLDT |
| ☐ | `mov dr7, 0x400` | no breakpoints | 3B 18.2.4 |

**2. The marks**, once for each set of tables, before `mov cr3`. rdi: the page tables, rsi: the segments

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `mov rdx, 0x60`; `mov rcx, 0`; `lea r8, [rdi+0x4000]` | the two marks; nothing; the end of the tables | 3A 5.8 |
| ☐ | `mov rax, [rdi]`; `cmp rax, rcx`; `je` two lines on | an entry that is 0 stays 0 | |
| ☐ | `or rax, rdx`; `mov [rdi], rax` | "accessed" (bit 5) and "dirty" (bit 6) are set | 3A 5.8 |
| ☐ | `lea rdi, [rdi+8]`; `cmp rdi, r8`; `jne` to the second line | the next of 2048 entries | |
| ☐ | `mov rdx, 1<<40`; for 8, 16, 24, 32: `mov rax, [rsi+..]`; `or rax, rdx`; `mov [rsi+..], rax` | "accessed" in the four segments | 3A 3.4.5.1 |

**3. Down.** S is the end of our stack; rdi = S - 176, where a stopped program begins

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `mov ds, es, fs, gs, 0x1B` | nothing of the last program stays in them (not in `way.S` yet) | 2B MOV; 3A 3.4.4 |
| ☐ | `lea rsp, [rdi]` | rsp leads to the saved registers | |
| ☐ | `pop` r15 r14 r13 r12 r11 r10 r9 r8 rdi rsi rbp rbx rdx rcx rax | each takes 8 bytes, rsp goes up by 8 | 2B POP |
| ☐ | `lea rsp, [rsp+16]` | over the number and the code | |
| ☐ | `iretq` | takes rip, cs, flags, rsp, ss from the stack; both segments are of ring 3; goes there | 2A IRET; 3A 7.14.3 |

**4. Up: what the processor does by itself** at trap n out of ring 3 (`trap` in `Level.lean`)

| ☐ | step | place |
|---|---|---|
| ☐ | takes gate n; for `int n` it must be open to ring 3, else fault 13 with code 8 n + 2 | 3A 7.12.1.2, 7.13 |
| ☐ | takes rsp from the task state, bytes 4 to 11, rounded down to a multiple of 16 | 3A 7.14.2, 8.7 |
| ☐ | puts there ss, rsp, flags, cs, rip, and for 8, 10 to 14, 17, 21, 29, 30 a code | 3A 7.14.2, table 7-1 |
| ☐ | TF, IF, NT, RF, VM become 0; ss becomes 0; ring 0; goes on at the address in the gate | 3A 7.12.1.3, 7.14 |

**5. Our first instructions**

| ☐ | instruction | what it does | place |
|---|---|---|---|
| ☐ | `push 0` (not for the ten with a code), `push n`, `jmp save` | piece n, 16 bytes long: so each trap leaves the same picture | 2B PUSH |
| ☐ | `push` rax rcx rdx rbx rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 | all registers lie on our stack, 176 bytes in all | 2B PUSH |
