/* SPDX-License-Identifier: GPL-2.0-only
   TEST: started by the firmware (rdx: its table). Takes 12 MiB at 0x10000000, puts min.S, ring 3's bytes and the cases there, switches the interrupts off for good, and goes there. The firmware is not used again. */
.intel_syntax noprefix
.globl efi_main
.text
efi_main:
  sub rsp, 56
  mov rax, 0x10000000
  mov [rsp + 40], rax
  mov rax, [rdx + 96]               /* boot services */
  mov ecx, 2                        /* at this address */
  mov edx, 1
  mov r8d, 3072
  lea r9, [rsp + 40]
  call [rax + 40]                   /* AllocatePages */
  test rax, rax
1: jnz 1b
  cli
  cld
  mov edi, 0x10000000
  mov ecx, 12 * 1048576 / 8
  rep stosq
  .irp f, min, user, cases
  lea rsi, [rip + \f]
  mov edi, OFFSET at_\f
  mov ecx, OFFSET size_\f
  rep movsb
  .endr
  mov al, 0xFF
  out 0x21, al                      /* no interrupt from the old controller */
  out 0xA1, al
  mov eax, 0xFEE00080
  mov dword ptr [rax], 0xFF         /* nor from the new one */
  mov eax, 0x10000000
  jmp rax
.set at_min, 0x10000000
.set at_user, 0x10200000
.set at_cases, 0x10400000
min: .incbin "min.bin"
.set size_min, . - min
user: .incbin "user.bin"
.set size_user, . - user
cases: .incbin "cases.bin"
.set size_cases, . - cases
