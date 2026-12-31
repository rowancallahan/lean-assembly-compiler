/* SPDX-License-Identifier: GPL-2.0-only
   For trip.py: lies at 0x10010000, after min.S has set the machine up; the bytes of way.S lie at 0x10004000 in place of min.S's pieces. TEST. */
.intel_syntax noprefix
.code64
.set S, 0x1000AFE0
.set WAY, 0x10004000
start:
  lea rdi, [0x10006000]
  lea rsi, [0x10000800]
  jmp marked - 0x10010000 - 5 + WAY + 0x1080 - marked + 0x10010005
.org 0x100
marked:                         /* `marks` ends here: a program that has never run is laid on the stack */
  lea rsi, [rip + first]
  lea rdi, [S - 176]
  mov ecx, 22
  cld
  rep movsq
  lea rdi, [S - 176]
  jmp down
.org 0x200
look:                           /* `save` ends here: note what lies there, go on at the next of the three programs */
  mov rdi, [rip + place]
  lea rsi, [S - 176]
  mov ecx, 22
  cld
  rep movsq
  mov [rip + place], rdi
  add qword ptr [S - 40], 0x40
  and qword ptr [S - 40], -0x40
  inc dword ptr [rip + count]
  cmp dword ptr [rip + count], 4
  je 1f
  lea rdi, [S - 176]
down:
  mov rax, WAY + 0x1040
  jmp rax
1: mov dword ptr [0x10000400], 0x600D
  jmp 1b
.balign 8
place: .quad 0x10600000
count: .quad 0
first:
