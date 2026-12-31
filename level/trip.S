/* SPDX-License-Identifier: GPL-2.0-only
   For trip.py: lies at 0x10010000; the firmware's loader jumps here. The bytes of way.S lie at 0x10004000 in place of min.S's pieces; of min.S only the tables are used. TEST. */
.intel_syntax noprefix
.code64
.set S, 0x1000AFE0
.set WAY, 0x10004000
start:                          /* a program that has never run is laid on the stack; then `once` */
  cld
  lea rsi, [rip + first]
  lea rdi, [S - 176]
  mov ecx, 22
  rep movsq
  lea rdi, [0x10006000]
  lea rsi, [0x10000800]
  lea rbx, [rip + pointers]
  lea r13, [S - 176]
  lea rsp, [S - 40]
  mov rax, WAY + 0x108F
  jmp rax
.org 0x100
look:                           /* `save` ends here: note what lies there, go on at the next of the programs */
  mov rdi, [rip + place]
  mov rsi, rsp                  /* S - 176; lower after a fault in `once` */
  mov ecx, 22
  cld
  rep movsq
  mov [rip + place], rdi
  cmp dword ptr [rip + where], 2        /* only the first one */
  je 1f
  add qword ptr [S - 40], 0x40
  and qword ptr [S - 40], -0x40
  inc dword ptr [rip + count]
  cmp dword ptr [rip + count], 4
  je 1f
  lea rdi, [S - 176]
  mov rax, WAY + 0x1040
  jmp rax
1: mov dword ptr [0x10000400], 0x600D
  cmp dword ptr [rip + where], 1        /* for the NMI: wait in ring 3, or here */
  jne 1b
  lea rdi, [S - 176]
  mov rax, WAY + 0x1040
  jmp rax
  .balign 8
place: .quad 0x10600000
count: .quad 0
where: .quad WHERE
pointers: .short 55
  .quad 0x10000800
  .org pointers + 16
  .short 4095
  .quad idt
first:
