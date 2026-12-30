/* SPDX-License-Identifier: GPL-2.0-only
   The way into ring 3 and back: all the assembly of the sandbox, beside start/entry.S. It lies at the start of one page of 2 MiB, BOSS, which has the same address in the firmware's tables, in ours and in those of each process (there for ring 0 only).
   No decision about a request is made here. Called with a jump, r15: where to go on; all registers are lost.
     BOSS + 0  enter: rcx a context in our window, rdx the page tables of the process. Comes back when the processor has left ring 3, for whatever reason; then all of it is in the context.
     BOSS + 16 begin: looks at the processor, once more or for the first time; rax: its clock, or 0 if something is missing.
     BOSS + INTS + 4 * n: a function for the gate of entry.S: `int n; ret`. An interrupt that came in ring 3 is given to the firmware so: its own handler runs, as if it had come there.
   A context, 1024 bytes: 0 the registers of x87, SSE and AVX (xsave); 832 rax rcx rdx rbx rsp rbp rsi rdi r8 .. r15; 960 rip, flags, number, error code, cr2, code segment, clock.
   After Intel's manual, volume 3: 3.4.5, 4.5, 6.12, 6.14, 7.7, 13; the pattern of nano's Testing/programs/drivers/box.c, see CREDITS.md. UNPROVEN. */
.intel_syntax noprefix
.text
.set STUBS, 0x4000
.set INTS, 0x5000
.set SEGS, 0x8000                   /* made by boxgates: segments, task state, gates */
.set TSS, 0x8100
.set GATES, 0x9000
.set CTX, 0xA000
.set STACK, 0x21000                 /* its end */
.set REGS, 832
boss:
  jmp enter
.balign 16
begin:
  mov [rip + from], r15
  xor r8d, r8d
  str ax                            /* a task of the firmware's own: not known here */
  test ax, ax
  jnz 9f
  mov eax, 0x80000001
  cpuid
  bt edx, 20                        /* pages can be not executable */
  jnc 9f
  mov r9, cr4
  bt r9, 17                         /* PCID */
  jc 9f
  and r9d, 64                       /* machine checks as the firmware has them */
  or r9d, 0x40624                   /* TSD: no clock in ring 3; PAE, SSE, XSAVE. All else is off, also global pages */
  mov eax, 7
  xor ecx, ecx
  cpuid
  bt ecx, 2
  jnc 1f
  bts r9, 11                        /* UMIP */
1: bt ebx, 7
  jnc 1f
  bts r9, 20                        /* SMEP */
1: bt ebx, 20
  jnc 1f
  bts r9, 21                        /* SMAP */
1: mov [rip + cr4_new], r9
  mov ecx, 0xC0000080
  rdmsr
  and eax, -2                       /* no syscall */
  bts eax, 11
  wrmsr
  mov ecx, 0x174                    /* no sysenter */
  xor eax, eax
  xor edx, edx
  wrmsr
  lfence
  rdtsc
  mov r8d, eax
  shl rdx, 32
  or r8, rdx
9: mov rax, r8
  mov r15, [rip + from]
  jmp r15

enter:
  mov [rip + from], r15
  mov [rip + home], rcx
  cld
  mov rsi, rcx
  lea rdi, [rip + boss + CTX]
  mov ecx, 128
  rep movsq
  lea rsp, [rip + boss + STACK]
  mov rax, cr3
  mov [rip + cr3_old], rax
  mov rax, cr4
  mov [rip + cr4_old], rax
  mov rax, cr0
  mov [rip + cr0_old], rax
  sgdt [rip + gdt_old]
  sidt [rip + idt_old]
  mov [rip + cs_old], cs
  mov [rip + ss_old], ss
  and eax, -13                      /* cr0: no trap at the first SSE instruction; pages that are not writable are so for ring 0, too */
  or eax, 0x10022
  mov cr0, rax
  mov cr3, rdx
  mov rax, [rip + cr4_new]
  mov cr4, rax
  lea rax, [rip + boss + SEGS]
  mov [rip + gdt_new + 2], rax
  lea rax, [rip + boss + GATES]
  mov [rip + idt_new + 2], rax
  lgdt [rip + gdt_new]
  lidt [rip + idt_new]
  and byte ptr [rip + boss + SEGS + 45], 0xFD       /* the processor marks a task as busy */
  mov eax, 0x28
  ltr ax
  xor eax, eax
  lldt ax
  mov eax, 0x1B
  mov ds, eax
  mov es, eax
  mov fs, eax
  mov gs, eax
  lea rbx, [rip + boss + CTX + REGS]
  push 0x1B
  push [rbx + 8 * 4]
  mov rax, [rbx + 8 * 17]
  and eax, 0x254DD5                 /* only flags that ring 3 may have */
  or eax, 0x202                     /* interrupts on */
  push rax
  push 0x23
  push [rbx + 8 * 16]
  mov eax, 0x400                    /* no debug registers */
  mov dr7, rax
  mov eax, 7
  xor edx, edx
  xrstor [rip + boss + CTX]
  .irp r, 15, 14, 13, 12, 11, 10, 9, 8
  mov r\r, [rbx + 8 * \r]
  .endr
  mov rdi, [rbx + 8 * 7]
  mov rsi, [rbx + 8 * 6]
  mov rbp, [rbx + 8 * 5]
  mov rdx, [rbx + 8 * 2]
  mov rcx, [rbx + 8 * 1]
  mov rax, [rbx]
  mov rbx, [rbx + 8 * 3]
  verw [rip + data]                 /* clears the buffers of some processors; the flags come with iretq */
  iretq
trap:                               /* on the stack: number, error code, rip, cs, flags, rsp, ss */
  push rbx
  lea rbx, [rip + boss + CTX + REGS]
  mov [rbx], rax
  mov [rbx + 8 * 1], rcx
  mov [rbx + 8 * 2], rdx
  pop [rbx + 8 * 3]
  mov [rbx + 8 * 5], rbp
  mov [rbx + 8 * 6], rsi
  mov [rbx + 8 * 7], rdi
  .irp r, 8, 9, 10, 11, 12, 13, 14, 15
  mov [rbx + 8 * \r], r\r
  .endr
  pop [rbx + 8 * 18]
  pop [rbx + 8 * 19]
  pop [rbx + 8 * 16]
  pop [rbx + 8 * 21]
  pop [rbx + 8 * 17]
  pop [rbx + 8 * 4]
  lea rsp, [rip + boss + STACK]
  push 2
  popfq
  mov rax, cr2
  mov [rbx + 8 * 20], rax
  lfence
  rdtsc
  shl rdx, 32
  or rax, rdx
  mov [rbx + 8 * 22], rax
  mov eax, 7
  xor edx, edx
  xsave [rip + boss + CTX]
  fninit                            /* AMD: xrstor alone would leave the place of the last x87 instruction */
  xrstor [rip + clean]              /* the process may have changed how numbers are rounded */
  mov rax, [rip + cr4_old]
  mov cr4, rax
  mov rax, [rip + cr3_old]
  mov cr3, rax
  mov rax, [rip + cr0_old]
  mov cr0, rax
  lgdt [rip + gdt_old]
  lidt [rip + idt_old]
  mov eax, [rip + ss_old]
  mov ds, eax
  mov es, eax
  mov fs, eax
  mov gs, eax
  mov rcx, rsp
  push rax
  push rcx
  push 2
  push [rip + cs_old]
  lea rax, [rip + 1f]
  push rax
  iretq                             /* the firmware's code segment; it also lets the next NMI through */
1: lea rsi, [rip + boss + CTX]
  mov rdi, [rip + home]
  mov ecx, 128
  rep movsq
  mov r15, [rip + from]
  jmp r15

.balign 64
clean: .fill 24, 1, 0
  .long 0x1F80
  .fill 804, 1, 0
.balign 8
from: .quad 0
home: .quad 0
cr0_old: .quad 0
cr3_old: .quad 0
cr4_old: .quad 0
cr4_new: .quad 0
cs_old: .quad 0
ss_old: .quad 0
data: .quad 0x10
gdt_old: .quad 0, 0
idt_old: .quad 0, 0
gdt_new: .short 7 * 8 - 1
  .quad 0
  .balign 8
idt_new: .short 4095
  .quad 0

/* For a process, at the last page of its code: where a program made by nano goes at its end (rdi status, rsi length of the output, which lies at 0x82000000). Runs in ring 3 like any other code of the process. */
.org 0x3F00
stub:
  mov r12, rdi
  mov rbx, rsi
  mov edi, 0x82000000
1: mov esi, 4096
  cmp rbx, rsi
  cmovb rsi, rbx
  mov eax, 3
  int 0x80
  add rdi, rsi
  sub rbx, rsi
  jnz 1b
  mov rdi, r12
  xor eax, eax
  int 0x80
.org STUBS
.set n, 0
.rept 256                           /* 16 bytes for each number: an error code if the processor gives none */
  .if n == 8 || (n >= 10 && n <= 14) || n == 17 || n == 21 || n == 29 || n == 30
  .else
  push 0
  .endif
  push n
  jmp trap
  .balign 16
  .set n, n + 1
.endr
.org INTS
.set n, 0
.rept 256
  .byte 0xCD, n
  ret
  nop
  .set n, n + 1
.endr
.org 0x5400
