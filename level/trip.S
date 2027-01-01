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
  movabs r14, 0x340624          /* cr4 as it stays; trip.py puts other numbers here, too */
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
1: cmp dword ptr [rip + where], 3        /* for rattle/way.py: say it on the serial port: the registers of `Rights`, the 256 KiB of ring 0, the four programs as they were stopped */
  je say
3: mov dword ptr [0x10000400], 0x600D
  cmp dword ptr [rip + where], 1        /* for the NMI: wait in ring 3, or here */
  jne 3b
  lea rdi, [S - 176]
  mov rax, WAY + 0x1040
  jmp rax
say:
  mov rax, cr0
  mov [rip + seen], rax
  mov rax, cr3
  mov [rip + seen + 8], rax
  mov rax, cr4
  mov [rip + seen + 16], rax
  mov rax, dr7
  mov [rip + seen + 24], rax
  mov ecx, 0xC0000080
  rdmsr
  mov [rip + seen + 32], eax
  str [rip + seen + 40]
  sldt [rip + seen + 42]
  mov [rip + seen + 44], ds
  mov [rip + seen + 46], fs
  sgdt [rip + seen + 48]
  sidt [rip + seen + 64]
  mov dx, 0x3F8
  lea rsi, [0x10000000]
  mov ecx, 0x12000
2: lodsb
  out dx, al
  dec ecx
  jnz 2b
  mov esi, 0x10600000
  mov ecx, 704
2: lodsb
  out dx, al
  dec ecx
  jnz 2b
  cli
  hlt
  .balign 8
seen: .fill 10, 8, 0
place: .quad 0x10600000
count: .quad 0
where: .quad WHERE
pointers: .short 55
  .quad 0x10000800
  .org pointers + 16
  .short 4095
  .quad idt
first:
