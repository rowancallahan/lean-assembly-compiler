/* SPDX-License-Identifier: GPL-2.0-only
   What the firmware (UEFI) starts, and the gate: 26 instructions, those for which the model of the processor has no words, and what cannot be apart from them. ENTRY.md explains each.
   All else is machine code from Lean, base.lean: PREP, which checks the processor, takes the memory, makes the tables and copies the gate and the image; and IMAGE, for the window at 0x80000000.
   The gate: the base gives a function of the firmware in rax, its arguments in rcx, rdx, r8, r9, r10, and in r15 where to go on. The function runs as the firmware wants it: its page tables, its stack, its interrupts. The result comes back in rax. No decision is made here.
   UNPROVEN: ASSUMPTIONS.md says what is assumed of it; ../test/gate.py compares that with QEMU. AVX as in nano's Testing/programs/uefi/boot.c; see CREDITS.md. */
.intel_syntax noprefix
.text
.globl efi_main
efi_main:
  sub rsp, 88                       /* makes rsp a multiple of 16 again; room for the functions of the firmware, the fifth argument at 32 and a number of prep at 64 */
  mov r13, rdx                      /* the system table */
  mov eax, 1
  cpuid
  mov rbp, cr4
  mov rdi, cr3
  lea rbx, [rip + prep]
  jmp rbx

.balign 16
stub:                               /* 144 bytes before prep: prep calls the firmware */
  call rax
  jmp r15
.balign 16
gate:                               /* 128 bytes; the copy runs, below 2 GiB, where both sets of tables show the same */
  mov rbx, [rip + theirs]
  mov cr3, rbx
  lidt [rip + idt]
  mov rsp, [rip + stack]
  mov [rsp + 32], r10
  sti
  call rax
begin:
  cli
  lidt [rip + none]                 /* under our tables no interrupt finds a handler: one that cannot be held back ends in a reset */
  mov rbx, [rip + ours]
  mov cr3, rbx
  jmp r15
.org gate + 64, 0xCC
  sidt [rip + idt]                  /* here prep goes on, once */
  mov cr4, rbp
  xsetbv
  jmp begin
.org gate + 80, 0xCC
theirs: .quad 0
ours: .quad 0
stack: .quad 0
idt: .fill 10, 1, 0
none: .fill 10, 1, 0
.org gate + 128
prep: .incbin "prep"
image: .incbin "image"
