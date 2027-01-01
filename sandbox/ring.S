/* SPDX-License-Identifier: GPL-2.0-only
   The way into ring 3 and back: all the assembly of the sandbox, beside start/entry.S. It lies at the start of one page of 2 MiB, BOSS, which has the same address in the firmware's tables, in ours and in those of each process (there for ring 0 only).
   No decision about a request is made here. Called with a jump, r15: where to go on; all registers are lost.
     BOSS + 0  enter: rcx a context in our window, rdx the page tables of the process. Comes back when the processor has left ring 3, for whatever reason; then all of it is in the context.
     BOSS + 16 begin: looks at the processor, once more or for the first time; rax: its clock, or 0 if something is missing.
     BOSS + 8 note: a function for the gate of entry.S, called once, before all else: the firmware's own page tables are in cr3 then; it writes down where they are.
     BOSS + INTS + 4 * n: a function for the gate of entry.S: `int n; ret`. An interrupt that came in ring 3 is given to the firmware so: its own handler runs, as if it had come there.
     BOSS + SIX: a function for the gate, too: r10: the real address of a function of the firmware with six arguments, the fifth and the sixth; the gate has room for five.
     BOSS + TEN: the same with ten.
   A context, 1024 bytes: 0 the registers of x87, SSE and AVX (xsave); 832 rax rcx rdx rbx rsp rbp rsi rdi r8 .. r15; 960 rip, flags, number, error code, cr2, code segment, clock.
   After Intel's manual, volume 3: 3.4.5, 4.5, 6.12, 6.14, 7.7, 13; the pattern of nano's Testing/programs/drivers/box.c, see CREDITS.md. UNPROVEN. */
.intel_syntax noprefix
.text
.set STUBS, 0x4000
.set INTS, 0x5000
.set SIX, 0x5400
.set TEN, 0x5440
.set SEGS, 0x8000                   /* made by boxgates: segments, task state, gates */
.set TSS, 0x8100
.set GATES, 0x9000
.set CTX, 0xA000
.set STACK, 0x21000                 /* its end */
.set REGS, 832
boss:
  jmp enter
.balign 8
  jmp note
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
  bt r9, 7                          /* global pages: `mov cr3` would leave old ones in place of our window */
  jc 9f
  bt r9, 23                         /* CET: shadow stacks */
  jc 9f
  bt r9, 18                         /* XSAVE as entry.S has it; else `xsetbv` is no instruction */
  jnc 9f
  mov [rip + cr4_seen], r9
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
  and eax, -2                       /* EFER.SCE off: `syscall` in ring 3 is no instruction; else it would enter ring 0 at an address of the firmware, on the stack of ring 3 */
  bts eax, 11                       /* EFER.NXE on: bit 63 of a page table means: not executable; else it would be a forbidden bit */
  wrmsr                             /* EFER; else the two lines above have no effect */
  mov ecx, 0x174                    /* no sysenter */
  xor eax, eax
  xor edx, edx
  wrmsr                             /* SYSENTER_CS = 0: `sysenter` in ring 3 is a fault */
  /* and what no program here needs, where the processor has a switch for it. Writing a switch that is not there is a fault: so `cpuid` is asked first. switches.py tries this part with the answers of several processors.
     Where the numbers stand: Intel's manual, volume 4, edition 093, table 2-2, pages 2-13 (E1), 2-14 (10A), 2-16 (10F, 122); for `cpuid` as a fault (CE, 140, and AMD's C0010015) Linux, arch/x86/include/asm/msr-index.h: MSR_PLATFORM_INFO_CPUID_FAULT, MSR_MISC_FEATURES_ENABLES_CPUID_FAULT, MSR_K7_HWCR_CPUID_USER_DIS */
  mov eax, 7
  xor ecx, ecx
  cpuid
  mov esi, ecx
  mov edi, edx
  bt edi, 29                        /* there is a list of capabilities, IA32_ARCH_CAPABILITIES */
  jnc 1f
  mov ecx, 0x10A
  rdmsr
  bt eax, 7                         /* and in it: IA32_TSX_CTRL */
  jnc 1f
  mov ecx, 0x122
  rdmsr
  or eax, 3                         /* no transactions: each ends at once, and `cpuid` does not offer them. In one, a forbidden read would fail without a trap */
  wrmsr
1: bt edi, 13                       /* an older switch for the same, TSX_FORCE_ABORT */
  jnc 1f
  mov ecx, 0x10F
  rdmsr
  or eax, 1
  wrmsr
1: bt esi, 5                        /* `umwait` and `tpause` */
  jnc 1f
  mov ecx, 0xE1
  mov eax, 5                        /* IA32_UMWAIT_CONTROL: wait for 4 ticks of the clock at most, not in the deeper state */
  xor edx, edx
  wrmsr
1: xor eax, eax                     /* `cpuid` in ring 3 is a fault, too. Intel says in MSR_PLATFORM_INFO whether it can do that; no bit of `cpuid` says that this register is there, so only for models of which we know it: 0x8E and 0x9E (Kaby Lake to Comet Lake), and in no virtual machine */
  cpuid
  cmp ebx, 0x756E6547               /* "Genu" */
  jne 2f
  mov eax, 1
  cpuid
  bt ecx, 31
  jc 3f
  and eax, 0x0FFF0FF0
  cmp eax, 0x806E0
  je 1f
  cmp eax, 0x906E0
  jne 3f
1: mov ecx, 0xCE
  rdmsr
  bt eax, 31
  jnc 3f
  mov ecx, 0x140                    /* MISC_FEATURE_ENABLES */
  rdmsr
  or eax, 1
  wrmsr
  jmp 3f
2: mov eax, 0x80000000              /* AMD has a bit for it: CpuidUserDis */
  cpuid
  cmp eax, 0x80000021
  jb 3f
  mov eax, 0x80000021
  cpuid
  bt eax, 17
  jnc 3f
  mov ecx, 0xC0010015               /* HWCR */
  rdmsr
  bts edx, 3
  wrmsr
3:
  lfence
  rdtsc
  mov r8d, eax
  shl rdx, 32
  or r8, rdx
9: mov rax, r8
  mov r15, [rip + from]
  jmp r15

note:
  mov rax, cr3
  mov [rip + cr3_theirs], rax
  ret

enter:
  mov rax, cr4
  cmp rax, [rip + cr4_seen]         /* has the firmware changed it since `begin`? */
  jne 9f
  mov r8, rdx
  mov r9, rcx
  mov eax, 7
  xor ecx, ecx
  xor edx, edx
  xsetbv                            /* x87, SSE, AVX and no more, also if the firmware has changed it: ring 3 has no registers that we do not keep */
  mov rdx, r8
  mov rcx, r9
  mov [rip + from], r15
  mov [rip + home], rcx
  cld                               /* forward: `rep movsq` goes up */
  mov rsi, rcx
  lea rdi, [rip + boss + CTX]
  mov ecx, 128
  rep movsq
  lea rsp, [rip + boss + STACK]     /* empty again: all that the processor pushed is in the context now */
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
  mov cr0, rax                      /* before ring 3: MP, NE, WP on, EM, TS off, as above */
  lea rax, [rip + boss + SEGS]
  mov [rip + gdt_new + 2], rax
  lea rax, [rip + boss + GATES]
  mov [rip + idt_new + 2], rax
  lgdt [rip + gdt_new]              /* segments and gates first, as long as the firmware's tables show both sets: an NMI after `mov cr3` must find gates that are there */
  lidt [rip + idt_new]              /* up to here an NMI is a reset: entry.S has left an empty table of gates */
  mov cr3, rdx                      /* the tables of the process; no global pages, so nothing of the old ones stays in the TLB */
  mov rax, [rip + cr4_new]
  mov cr4, rax                      /* cr4_new, see `begin`: no clock for ring 3; ring 0 neither runs nor touches its pages by mistake */
  and byte ptr [rip + boss + SEGS + 45], 0xFD       /* the processor marks a task as busy */
  mov eax, 0x28
  ltr ax                            /* the task state: the stack for a trap out of ring 3, and no ports. Loaded each time: the firmware may have changed the register */
  xor eax, eax
  lldt ax                           /* no local segments: ring 3 cannot name one */
  mov eax, 0x1B
  mov ds, eax                       /* data segment of ring 3 */
  mov es, eax                       /* data segment of ring 3 */
  mov fs, eax                       /* data segment of ring 3 */
  mov gs, eax                       /* the bases of fs and gs become 0, too */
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
  fninit                            /* AMD: xrstor may leave the place of the firmware's last x87 instruction */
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
  verw [rip + data]                 /* clears the buffers of some processors; it changes a flag, but the flags come with iretq */
  iretq                             /* ring 3: code segment, stack segment and flags are ours, address and stack pointer those of the context */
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
  lea rsp, [rip + boss + STACK]     /* our stack: the firmware's is not in the tables of a process */
  push 2
  popfq                             /* flags of ring 3 (direction, alignment, nested task) must not reach our code */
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
  mov cr4, rax                      /* the firmware's cr4: its handlers may want what we have switched off */
  mov rax, [rip + cr3_theirs]
  mov cr3, rax                      /* the firmware's own tables: its segments may lie where our tables show the window. BOSS and its gates are in all of them */
  mov rax, [rip + cr0_old]
  mov cr0, rax                      /* the firmware's cr0 */
  lgdt [rip + gdt_old]              /* the firmware's segments, for its handlers; for one instruction an NMI finds these and our gates: `sys` stops then, or it is a reset */
  lidt [rip + idt_old]              /* what was there at `enter`: the empty table of entry.S; from here on an NMI is a reset */
  mov eax, [rip + ss_old]
  mov ds, eax                       /* data segment of the firmware */
  mov es, eax                       /* data segment of the firmware */
  mov fs, eax                       /* data segment of the firmware */
  mov gs, eax                       /* the bases of fs and gs become 0, too */
  mov rcx, rsp
  push rax
  push rcx
  push 2
  push [rip + cs_old]
  lea rax, [rip + 1f]
  push rax
  iretq                             /* the firmware's code segment; it also lets the next NMI through */
1: mov rax, [rip + cr3_old]
  mov cr3, rax                      /* our tables again: `home` lies in the window */
  lea rsi, [rip + boss + CTX]
  mov rdi, [rip + home]
  mov ecx, 128
  rep movsq
  mov r15, [rip + from]
  jmp r15

9: mov qword ptr [rcx + REGS + 8 * 18], 8         /* for `sys` this is a double fault: STOP */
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
cr3_theirs: .quad 0
cr4_old: .quad 0
cr4_new: .quad 0
cr4_seen: .quad 0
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
.org SIX
  sub rsp, 56
  mov rax, [r10 + 8]
  mov [rsp + 32], rax
  mov rax, [r10 + 16]
  mov [rsp + 40], rax
  call [r10]
  add rsp, 56
  ret
.org TEN                             /* the same with ten arguments, the fifth to the tenth at r10 + 8 .. 48: the screen's Blt */
  sub rsp, 88
  .irp i, 1, 2, 3, 4, 5, 6
  mov rax, [r10 + 8 * \i]
  mov [rsp + 24 + 8 * \i], rax
  .endr
  call [r10]
  add rsp, 88
  ret
.org 0x54C0
