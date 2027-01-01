/* SPDX-License-Identifier: GPL-2.0-only
   Our own code around ring 3, without tests: the 256 pieces, saving the registers, loading them, and the marks. Way.lean has the same bytes, and proofs about them; way.py compares the two. ({disp32} and .byte: only to get the one long form of each instruction that the decoder knows)
   S is the end of the stack for the way up (rsp0 in the task state). A stopped program lies below it, 176 bytes: from S - 8 down ss rsp flags cs rip code number, then rax rcx rdx rbx rbp rsi rdi r8 .. r15. */
.intel_syntax noprefix
.code64
.text
way:
/* piece n, 16 bytes: where trap n lands. Three of them stop the machine without touching the stack. The processor has put the frame on the stack, and for ten numbers a code; for the others we put a 0 there */
.set n, 0
.rept 256
  .if n == 2 || n == 8 || n == 18
  hlt                           /* NMI, double fault, machine check: the machine stops, for good */
  {disp32} jmp 16 * n + way
  .else
  .if n == 8 || (n >= 10 && n <= 14) || n == 17 || n == 21 || n == 29 || n == 30
  .else
  .byte 0x68; .long 0           /* push 0 */
  .endif
  .byte 0x68; .long n           /* push n */
  {disp32} jmp save
  .endif
  .org 16 * (n + 1)
  .set n, n + 1
.endr
save:                           /* 0x1000 */
  push rax
  push rcx
  push rdx
  push rbx
  push rbp
  push rsi
  push rdi
  push r8
  push r9
  push r10
  push r11
  push r12
  push r13
  push r14
  push r15
.org 0x1040                     /* here the code that looks at the trap begins (not written yet) */
load:                           /* rdi: where a stopped program begins, S - 176 */
  movabs rax, 0x1B              /* nothing of the last program stays in ds, es, fs, gs */
  mov ds, eax
  mov es, eax
  mov fs, eax
  mov gs, eax
  {disp32} lea rsp, [rdi]
  pop r15
  pop r14
  pop r13
  pop r12
  pop r11
  pop r10
  pop r9
  pop r8
  pop rdi
  pop rsi
  pop rbp
  pop rbx
  pop rdx
  pop rcx
  pop rax
  {disp32} lea rsp, [rsp + 16]  /* over the number and the code */
  iretq
.org 0x108F
once:                           /* once, at the start. rdi: our page tables, 16 KiB; rsi: our table of segments; rbx: what lgdt reads, 10 bytes, and at rbx + 16 what lidt reads; r13: where the first program lies, S - 176, as if it had been stopped; rsp between there and S - 40 */
  cli                           /* no interrupts from devices from now on */
marks:
  movabs rdx, 0x60              /* "accessed" and "dirty" */
  movabs rcx, 0
  {disp32} lea r8, [rdi + 0x4000]
1: {disp32} mov rax, [rdi]
  cmp rax, rcx                  /* an entry that is 0 stays 0 */
  {disp32} je 2f
  or rax, rdx
  {disp32} mov [rdi], rax
2: {disp32} lea rdi, [rdi + 8]
  cmp rdi, r8
  {disp32} jne 1b
  movabs rdx, 0x10000000000     /* "accessed" in a segment */
  .irp i, 8, 16, 24, 32
  {disp32} mov rax, [rsi + \i]
  or rax, rdx
  {disp32} mov [rsi + \i], rax
  .endr
  lgdt [rbx]                    /* our segments, our gates */
  lidt [rbx + 16]
  movabs rcx, 0xC0000080        /* EFER: 64-bit mode, not-executable pages; no syscall */
  movabs rax, 0xD00
  movabs rdx, 0
  wrmsr
  movabs rcx, 0x174             /* no sysenter */
  movabs rax, 0
  wrmsr
  movabs rax, 0x24              /* PAE, no clock for ring 3; all else off, up to the next one */
  mov cr4, rax
  movabs rax, 0x80010033        /* PE MP ET NE WP PG */
  mov cr0, rax
  {disp32} lea rax, [rdi - 0x4000]
  mov cr3, rax                  /* from here on addresses mean what our tables say */
  {disp32} lea rax, [r14]       /* cr4 as it stays: also SSE and AVX, and what this processor has of UMIP, SMEP, SMAP (ring 0 may not run or touch a page of ring 3). Only now: the firmware may have marked its own pages so, and the next byte would be a fault */
  mov cr4, rax
  movabs rax, 0x28
  ltr ax
  movabs rax, 0
  lldt ax
  movabs rax, 0x400             /* no breakpoints */
  mov dr7, rax
  {disp32} lea rdi, [r13]
  {disp32} jmp load
.org 0x1200
