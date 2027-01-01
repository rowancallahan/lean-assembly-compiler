/* SPDX-License-Identifier: GPL-2.0-only
   The smallest way into ring 3 and back, as a test: it runs a list of cases in ring 0 and notes what comes of each. TEST, no part of the sandbox. For run.py, which compares with Level.lean.
   Of the instructions that Kraken does not know it uses only: once `lgdt lidt ltr lldt wrmsr`, mov to cr0, cr3, cr4, dr7, ds, es, fs, gs; for each case `iretq`. (`popfq` and `pushfq` are there only to test odd flags.)
   Lies at 0x10000000. Memory: 2 MiB for ring 0 (this), 2 MiB for ring 3, 2 MiB cases, 6 MiB results. */
.intel_syntax noprefix
.code64
.set BASE, 0x10000000
.set USER, BASE + 0x200000
.set CASES, BASE + 0x400000         /* the number of cases; from 64 on 48 bytes each: rip cs flags rsp ss, flags before */
.set RESULTS, BASE + 0x600000       /* 80 bytes each: number, code, rip, cs, flags, rsp, ss, our rsp, our flags, 0 */
.text
start:
  lgdt [rip + gdtr]
  lidt [rip + idtr]
  mov ecx, 0xC0000080               /* EFER: long mode, not-executable pages; no syscall */
  mov eax, 0xD00
  xor edx, edx
  wrmsr
  mov ecx, 0x174                    /* no sysenter */
  xor eax, eax
  wrmsr
  .ifndef GUARD
  .set GUARD, 0                     /* or 0x300000: SMEP and SMAP on as well */
  .endif
  mov eax, 0x24 + GUARD             /* cr4: PAE, no clock for ring 3; all else off */
  mov cr4, rax
  mov eax, 0x80010035               /* cr0: PE EM ET NE WP PG */
  mov cr0, rax
  lea rax, [rip + pml4]
  mov cr3, rax
  mov eax, 0x28
  ltr ax
  xor eax, eax
  lldt ax
  mov eax, 0x400
  mov dr7, rax
  mov eax, 0x1B
  mov ds, eax
  mov es, eax
  mov fs, eax
  mov gs, eax
next:
  lea rsp, [rip + stack0]
  mov rbx, [rip + index]
  cmp rbx, [CASES]
  jae done
  imul rbx, rbx, 48
  add rbx, CASES + 64
  push [rbx + 32]
  push [rbx + 24]
  push [rbx + 16]
  push [rbx + 8]
  push [rbx]
  push [rbx + 40]
  popfq
  iretq
trap:                               /* on the stack: our flags, number, code, rip, cs, flags, rsp, ss */
  mov rbx, [rip + index]
  imul rbx, rbx, 80
  add rbx, RESULTS
  pop [rbx + 64]
  .irp i, 0, 8, 16, 24, 32, 40, 48
  pop [rbx + \i]
  .endr
  mov [rbx + 56], rsp
  inc qword ptr [rip + index]
  jmp next
done:
  mov dword ptr [rip + finished], 0x600D
  .ifdef SERIAL                     /* for rattle/run.py: no memory to look at from outside, so say it on the serial port: our tables, then the results */
  cld
  mov dx, 0x3F8
  mov esi, BASE
  mov ecx, 0x9000
2: lodsb
  out dx, al
  dec ecx
  jnz 2b
  mov rsi, RESULTS
  mov rcx, [rip + index]
  imul rcx, rcx, 80
2: lodsb
  out dx, al
  dec rcx
  jnz 2b
  cli
  hlt
  .endif
1: jmp 1b
.balign 8
index: .quad 0
gdtr: .short gdt_end - gdt - 1
  .quad gdt
  .balign 8
idtr: .short 0xEFF                  /* the last 16 gates lie outside */
  .quad idt
.org 0x400
finished: .quad 0
.org 0x800
gdt:                                /* the eight lines that are used, then odd ones */
  .quad 0
  .quad 0x00AF9B000000FFFF          /* 08 code, ring 0 */
  .quad 0x00CF93000000FFFF          /* 10 data, ring 0 */
  .quad 0x00CFF3000000FFFF          /* 18 data, ring 3 */
  .quad 0x00AFFB000000FFFF          /* 20 code, ring 3 */
  .quad 0x1000890000000067 + ((tss - start) << 16), 0     /* 28 task state */
  .quad 0x00AF7B000000FFFF | (3 << 45)      /* 38 code 3, not present */
  .quad 0x00CF73000000FFFF          /* 40 data 3, not present */
  .quad 0x00CFF1000000FFFF          /* 48 data 3, read only */
  .quad 0x00AFFF000000FFFF          /* 50 code 3, conforming */
  .quad 0x00AF9F000000FFFF          /* 58 code 0, conforming */
  .quad 0x00EFFB000000FFFF          /* 60 code 3, L and D */
  .quad 0x00CFFB000000FFFF          /* 68 code 3 of 32 bits */
  .quad 0x00CFB3000000FFFF          /* 70 data 1 */
  .quad 0x00AFBB000000FFFF          /* 78 code 1 */
  .quad 0x00AFDB000000FFFF          /* 80 code 2 */
  .quad 0x00CFD3000000FFFF          /* 88 data 2 */
  .quad 0x00AFF9000000FFFF          /* 90 code 3 that cannot be read */
  .quad 0x0000820000000000          /* 98 a local table */
gdt_end:
  .quad 0x00AFFB000000FFFF          /* behind the end: good lines that must not count */
  .quad 0x00CFF3000000FFFF
.org 0xA00
tss: .long 0
  .quad stack0u, stack1, stack2     /* rsp0, rsp1, rsp2 */
  .quad 0
  .quad stackx, 0, 0, 0, 0, 0, 0    /* IST 1 */
  .quad 0
  .short 0, 0x68                    /* no ports: the list begins behind the end */
.org 0x1000
idt:
.macro GATE n, cs=0x08, kind=0x8E, ist=0, up=0
  .org 0x1000 + 16 * \n
  .short (0x4000 + 16 * \n) & 0xFFFF
  .short \cs
  .byte \ist, \kind
  .short 0x1000
  .long \up, 0
.endm
.set n, 0
.rept 256
  .if n == 0x80
  GATE n, , 0xEE
  .elseif n == 1
  GATE n, 0                         /* none: for a real trap 1 (TF) */
  .elseif n == 6
  GATE n, 0xB0                      /* behind the end: for a real fault 6 */
  .elseif n == 7
  GATE n, , 0x0E                    /* not present: for a real fault 7 */
  .elseif n == 0x90
  GATE n, , 0x6E                    /* not present */
  .elseif n == 0x92
  GATE n, 0x10, 0xEE                /* a data segment */
  .elseif n == 0x93
  GATE n, 0, 0xEE                   /* none */
  .elseif n == 0x95
  GATE n, 0xA8, 0xEE                /* behind the end */
  .elseif n == 0x96
  GATE n, 0x38, 0xEE                /* not present */
  .elseif n == 0x97
  GATE n, , 0xEE, 1                 /* its own stack */
  .elseif n == 0x98
  GATE n, , 0xE5                    /* a task gate */
  .elseif n == 0x9A
  GATE n, 0x68, 0xEE                /* 32 bits */
  .elseif n == 0x9B
  GATE n, 0x60, 0xEE                /* L and D */
  .elseif n == 0x9C
  GATE n, , 0xEE, 0, 0x8000         /* no address: bit 47 alone */
  .elseif n == 0x9D
  GATE n, 0x0B, 0xEE                /* the two low bits do not count */
  .elseif n == 0x9E
  GATE n, 0x0C, 0xEE                /* in the local table, and there is none */
  .elseif n == 0x9F
  GATE n, , 0xEC                    /* a call gate */
  .elseif n == 0xA0
  GATE n, , 0xAE                    /* open from ring 1 on */
  .elseif n == 0xA1
  GATE n, , 0xCE                    /* open from ring 2 on */
  .else
  GATE n
  .endif
  .set n, n + 1
.endr
.org 0x4000
.set n, 0
.rept 256
  .if n == 8 || (n >= 10 && n <= 14) || n == 17 || n == 21 || n == 29 || n == 30
  .else
  push 0
  .endif
  push n
  jmp common
  .balign 16
  .set n, n + 1
.endr
common:
  pushfq
  jmp trap
.org 0x6000                         /* MARK, from run.py: 0x60, the bits "accessed" and "dirty" are 1 already; or 0, then the processor writes them */
pml4: .quad pdpt + 7 + MARK
.org 0x7000
pdpt: .quad pd + 7 + MARK               /* 0x10000000 is number 128 in the first gigabyte */
.org 0x8000
pd: .org 0x8000 + 128 * 8
  .quad BASE + 0x83 + MARK, BASE + 0x200087 + MARK
  .quad BASE + 0x400083 + MARK, BASE + 0x600083 + MARK, BASE + 0x800083 + MARK, BASE + 0xA00083 + MARK
.org 0xA000
stack0:
.org 0xB000 - 24
stack0u:                            /* 8 more than a multiple of 16: the processor rounds down */
.org 0xC000
stack1:
.org 0xD000
stack2:
.org 0xE000
stackx:
.org 0xF000
