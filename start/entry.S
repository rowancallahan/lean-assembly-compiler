/* SPDX-License-Identifier: GPL-2.0-only
   What the firmware (UEFI) starts, and the gate. All else is machine code from Lean: IMAGE, written by base.lean, lies here as it is.
   The entry: 514 MiB of memory from the firmware; page tables in which the gigabyte from 0x80000000 on is the first 512 MiB of it, and nothing else; the AVX instructions on; zeros and the image into the window; five numbers for the base; then to 0x80000000, for ever.
   The gate: the base gives a function of the firmware in rax, its arguments in rcx, rdx, r8, r9, r10, and in r15 where to go on. The function runs as the firmware wants it: with its own page tables, its stack, interrupts on. Then back, with the result in rax. No decision is made here.
   UNPROVEN: these two are in the list of assumptions; ../test/gate.py compares what they do in QEMU with what is assumed. Page tables and AVX as in nano's Testing/programs/uefi/boot.c; see CREDITS.md. */
.intel_syntax noprefix
.text
.globl efi_main
efi_main:
  and rsp, -16
  sub rsp, 64
  mov rbx, rdx                      /* the system table */
  mov rsi, [rbx + 96]               /* the boot services; + 40: AllocatePages(1: below the number, 2: LoaderData, pages, number) */
  mov rax, cr4
  bt rax, 12                        /* five levels of tables: not known here */
  jc stop
  mov eax, 1
  push rbx
  cpuid
  pop rbx
  not ecx
  test ecx, 0x14000000              /* XSAVE and AVX */
  jnz stop
  mov rax, cr4
  bts rax, 18
  mov cr4, rax
  mov eax, 7
  xor edx, edx
  xor ecx, ecx
  xsetbv
  mov qword ptr [rsp + 40], -1
  mov r8d, 512 * 256 + 512
  call pages
  lea r12, [rax + 0x1FFFFF]
  and r12, -0x200000                /* the window's memory */
  mov dword ptr [rsp + 40], 0x7FFFFFFF
  mov dword ptr [rsp + 44], 0
  mov r8d, 4
  call pages
  mov r13, rax                      /* three tables and the gate, below the window: both sets of tables show it at the same place */
  cld
  mov rbp, 0x000FFFFFFFFFF000
  mov rsi, cr3
  and rsi, rbp
  mov rdi, r13
  mov ecx, 512
  rep movsq
  mov rsi, [r13]
  test esi, 1
  jz stop
  and rsi, rbp
  mov ecx, 512
  rep movsq
  lea rax, [r13 + 0x1003]
  mov [r13], rax
  lea rax, [r13 + 0x2003]
  mov [r13 + 0x1010], rax
  lea rax, [r12 + 0x83]
  mov ecx, 256
1: stosq                            /* pages of 2 MiB */
  add rax, 0x200000
  loop 1b
  xor eax, eax
  mov ecx, 256
  rep stosq
  lea rsi, [rip + gate]             /* rdi: r13 + 0x3000 */
  mov ecx, offset end - gate
  rep movsb
  lea r14, [r13 + 0x3000]
  mov rax, cr3
  mov [r14 + theirs - gate], rax
  mov [r14 + ours - gate], r13
  mov [r14 + stack - gate], rsp
  mov rdi, r12
  xor eax, eax
  mov ecx, 0x4000000 / 8
  rep stosq
  mov rdi, r12
  lea rsi, [rip + image]
  lea rcx, [rip + image_end]
  sub rcx, rsi
  rep movsb
  mov rax, 0x80000000
  mov rcx, r12
  sub rcx, rax
  mov rsi, [rbx + 96]
  mov [r12 + 0x3300010], rcx        /* base.lean, V */
  mov [r12 + 0x3300018], rsi
  mov [r12 + 0x3300020], r14
  mov [r12 + 0x3300028], rbx
  mov rcx, [rsi + 352]              /* CopyMem */
  mov [r12 + 0x3300030], rcx
  lea rcx, [r14 + begin - gate]
  jmp rcx
pages:                              /* one level deeper: the number lies at rsp + 48 */
  mov ecx, 1
  mov edx, 2
  lea r9, [rsp + 48]
  sub rsp, 40
  call [rsi + 40]
  add rsp, 40
  test rax, rax
  jnz stop
  mov rax, [rsp + 48]
  ret
stop:
  and rsp, -16
  sub rsp, 32
  mov rcx, [rbx + 64]
  lea rdx, [rip + word]
  call [rcx + 8]
2: jmp 2b
word: .short 'S', 'T', 'O', 'P', ':', ' ', 's', 't', 'a', 'r', 't', 0

.balign 16
gate:
  mov [rip + from], r15
  mov rbx, [rip + theirs]
  mov cr3, rbx
  mov rsp, [rip + stack]
  mov [rsp + 32], r10
  sti
  call rax
begin:
  cli
  mov rbx, [rip + ours]
  mov cr3, rbx
  mov r15, [rip + from]
  jmp r15
.balign 8
theirs: .quad 0
ours: .quad 0
stack: .quad 0
from: .quad 0x80000000
end:

.section .rdata, "dr"
image: .incbin "image"
image_end:
