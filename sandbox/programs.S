/* SPDX-License-Identifier: GPL-2.0-only
   Programs for the tests of the sandbox, made by test.py: one file for each `#ifdef`. rdi input, rsi its length, r8 output, rdx work, rsp its end, r15 the way out. */
.intel_syntax noprefix
.text
.macro finish s
  mov edi, \s
  xor eax, eax
  int 0x80
.endm
#ifdef script
/* Does what a list of three numbers of 8 bytes each says: k a b. The list is the input if there is one, else it stands behind the program.
   0 to 4: a request, rdi a, rsi b    5: write b to a    6: read 8 bytes at a    7: go to a    8: a request with the number a    9: finish with status 0    10: the flags and the stack get odd values, then a request that does nothing    11: waits a ms for a key (keys_test.py)
   Prints k, the answer in rax, and rdx (request 4), the 8 bytes at b (request 1) or at a (6). The first MiB of the output is filled before: the 8 bytes at p are p * 0x9E3779B97F4A7C15. */
  mov esp, 0x89000000
  lea r12, [rip + list]
  test rsi, rsi
  cmovnz r12, rdi
  mov edi, 0x82000000
  mov rcx, 0x9E3779B97F4A7C15
1: mov rax, rdi
  imul rax, rcx
  mov [rdi], rax
  add rdi, 8
  cmp edi, 0x82100000
  jb 1b
next:
  mov r13, [r12]
  mov r14, [r12 + 8]
  mov rbx, [r12 + 16]
  add r12, 24
  xor edx, edx
  mov rbp, 0x0123456789ABCDEF
  cmp r13, 4
  jbe 2f
  cmp r13, 5
  je 5f
  cmp r13, 6
  je 6f
  cmp r13, 7
  je 7f
  cmp r13, 8
  je 8f
  cmp r13, 9
  je 9f
  cmp r13, 11
  je 0f
  std
  vpcmpeqd ymm7, ymm7, ymm7
  push 0x244ed7                     /* arithmetic flags, direction, nested task, alignment, ID */
  popfq
  mov r11, rsp
  mov esp, 0
  mov eax, 99
  int 0x80
  mov rsp, r11
  pushfq
  pop rdx
  cld
  push 2
  popfq
  vpmovmskb ecx, ymm7               /* the wide registers stay */
  cmp ecx, -1
  jne bad
  jmp say
2: mov rax, r13
3: mov rdi, r14
  mov rsi, rbx
  mov r8, r12
  mov r9, r13
  mov r10, r14
  mov r11, rsp
  int 0x80
  cmp rdi, r14                      /* all else must stay */
  jne bad
  cmp rsi, rbx
  jne bad
  cmp r8, r12
  jne bad
  cmp r9, r13
  jne bad
  cmp r10, r14
  jne bad
  cmp r11, rsp
  jne bad
  mov rcx, 0x0123456789ABCDEF
  cmp rbp, rcx
  jne bad
  cmp r13, 1
  jne say
  test rax, rax
  jnz say
  mov rdx, [rbx]
  jmp say
5: mov [r14], rbx
  jmp next
6: xor eax, eax
  mov rdx, [r14]
  jmp say
7: jmp r14
8: mov rax, r14
  jmp 3b
0: mov eax, 6
  jmp 3b
9: finish 0
bad: finish 99
say:                                /* k, rax, rdx */
  push r8
  mov edi, 0x88800000
  push rdx
  push rax
  mov rax, r13
  call hex
  pop rax
  call hex
  pop rax
  call hex
  mov byte ptr [rdi - 1], 10
  mov rsi, rdi
  mov edi, 0x88800000
  sub rsi, rdi
  mov eax, 3
  int 0x80
  pop r8
  jmp next
hex:
  mov ecx, 16
1: rol rax, 4
  mov edx, eax
  and edx, 15
  cmp edx, 10
  jb 2f
  add edx, 39
2: add edx, 48
  mov [rdi], dl
  inc rdi
  loop 1b
  mov byte ptr [rdi], 32
  inc rdi
  ret
.balign 8
list:
#endif
#ifdef keys
/* For a person: shows each key that is pressed, its number and its letter, 4 hexadecimal digits each, until `q`; a dot for each 10 seconds without a key. Input, if there is one, for the tests: one letter.
   0: waits of 0 ms, for ever    c: computes for about a second between two waits    l: a wait that is too long    w: 20 waits of 50 ms, then the end    k: as without one */
  mov r12d, 10000
  xor r13d, r13d
  test rsi, rsi
  jz 1f
  movzx r13d, byte ptr [rdi]
  cmp r13d, '0'
  jne 0f
  xor r12d, r12d
0: cmp r13d, 'l'
  jne 0f
  mov r12d, 10001
0: cmp r13d, 'w'
  jne 1f
  mov r12d, 50
  mov r14d, 20
1: cmp r13d, 'c'
  jne 2f
  mov rcx, 1500000000
0: dec rcx
  jnz 0b
2: mov edi, r12d
  mov eax, 6
  int 0x80
  mov ebx, 0x82000000
  cmp rax, 1
  je 4f
  test rax, rax
  jz 3f
  neg rax
  mov edx, eax
  mov byte ptr [rbx], '!'
  inc ebx
  mov r12d, 1
  jmp 5f
3: cmp r13d, 'w'
  jne 0f
  dec r14d
  jnz 2b
  finish 0
0: test r12d, r12d
  jz 1b
  mov byte ptr [rbx], '.'
  inc ebx
  jmp 7f
4: mov ebp, edx
5: mov ecx, 32
6: sub ecx, 4
  mov eax, edx
  shr eax, cl
  and eax, 15
  add eax, '0'
  cmp eax, '9'
  jbe 0f
  add eax, 7
0: mov [rbx], al
  inc ebx
  test ecx, ecx
  jnz 6b
  mov byte ptr [rbx], ' '
  inc ebx
7: mov edi, 0x82000000
  mov esi, ebx
  sub esi, edi
  mov eax, 3
  int 0x80
  cmp byte ptr [rdi], '!'
  je 8f
  shr ebp, 16
  cmp ebp, 'q'
  jne 1b
8: finish 0
#endif
#ifdef in_
  in al, 0x60
#endif
#ifdef out_
  mov al, 0xfe
  out 0x64, al                      /* would start the machine again */
#endif
#ifdef cli_
  cli
#endif
#ifdef hlt_
  hlt
#endif
#ifdef iopl
  pushfq
  or qword ptr [rsp], 0x3000        /* asks for the ports: popf does not give them */
  popfq
  cli
#endif
#ifdef cr3_
  mov cr3, rax
#endif
#ifdef rcr0
  mov rax, cr0
#endif
#ifdef wrmsr_
  mov ecx, 0xc0000080
  wrmsr
#endif
#ifdef rdmsr_
  mov ecx, 0x1b
  rdmsr
#endif
#ifdef lidt_
  lidt [r8]
#endif
#ifdef lgdt_
  lgdt [r8]
#endif
#ifdef ltr_
  mov eax, 0x28
  ltr ax
#endif
#ifdef sidt_
  sidt [r8]
#endif
#ifdef sgdt_
  sgdt [r8]
#endif
#ifdef xsetbv_
  xor ecx, ecx
  xor edx, edx
  mov eax, 1
  xsetbv
#endif
#ifdef invlpg_
  invlpg [r8]
#endif
#ifdef clock
  rdtsc
#endif
#ifdef pmc
  xor ecx, ecx
  rdpmc
#endif
#ifdef int32_
  int 0x20                          /* as if the timer had come */
#endif
#ifdef int104
  int 0x68
#endif
#ifdef int2_
  int 2
#endif
#ifdef int14_
  int 14
#endif
#ifdef int3_
  int3
#endif
#ifdef int1_
  .byte 0xF1
#endif
#ifdef trace
  pushfq
  or qword ptr [rsp], 0x100
  popfq
  nop
#endif
#ifdef syscall_
  syscall
#endif
#ifdef sysent
  sysenter
#endif
#ifdef fsbase
  wrfsbase rax
#endif
#ifdef farret
  push 8                            /* the code segment of ring 0 */
  lea rax, [rip + 1f]
  push rax
  retfq
1:
#endif
#ifdef iret0
  xor eax, eax
  push rax
  push rsp
  push 2
  push 8
  lea rax, [rip + 1f]
  push rax
  iretq
1:
#endif
.macro back cs, ss, flags, rip, rsp      /* iretq with a frame made by hand */
  movabs rax, \rsp
  mov ecx, \ss
  push rcx
  push rax
  mov ecx, \flags
  push rcx
  mov ecx, \cs
  push rcx
  movabs rax, \rip
  push rax
  iretq
.endm
#ifdef ircs
  back 0x08, 0x10, 0x202, 0x80000000, 0x88001000
#endif
#ifdef ircs3
  back 0x0B, 0x13, 0x202, 0x80000000, 0x88001000
#endif
#ifdef irss
  back 0x23, 0x10, 0x202, 0x80000000, 0x88001000
#endif
#ifdef irtss
  back 0x2B, 0x1B, 0x202, 0x80000000, 0x88001000
#endif
#ifdef irrip
  back 0x23, 0x1B, 0x202, 0x800000000000, 0x88001000
#endif
#ifdef irnt
  push 0x4202
  popfq
  back 0x23, 0x1B, 0x202, 0x80000000, 0x88001000
#endif
#ifdef irfl
  back 0x23, 0x1B, 0x3000, "offset 1f", 0x88001000      /* all ports, no interrupts: neither is given */
1: pushfq
  pop rax
  and eax, 0x3200
  cmp eax, 0x200
  jne 2f
  finish 5
2: finish 6
#endif
#ifdef iredge
  mov rsp, 0x8ABFFFF0
  iretq
#endif
#ifdef retcs
  push 0x0B
  push 0
  retfq
#endif
#ifdef retss
  push 0x2B
  push 0
  retfq
#endif
.macro far way, sel
  mov qword ptr [r8], 0
  mov word ptr [r8 + 8], \sel
  rex.w \way fword ptr [r8]
.endm
#ifdef jm08
  far jmp, 0x08
#endif
#ifdef jm10
  far jmp, 0x10
#endif
#ifdef jm28
  far jmp, 0x28
#endif
#ifdef jm2b
  far jmp, 0x2B
#endif
#ifdef ca08
  far call, 0x08
#endif
#ifdef ca2b
  far call, 0x2B
#endif
#ifdef ldtss
  mov eax, 0x2B
  mov ds, eax
#endif
#ifdef ldldt
  mov eax, 7                        /* there is no local table */
  mov ds, eax
#endif
#ifdef mvss
  mov eax, 0x1B                     /* `mov ss` holds back a debug exception until behind the next instruction (CVE-2018-8897) */
  pushfq
  or qword ptr [rsp], 0x100
  popfq
  mov ss, eax
  int 0x80
#endif
#ifdef dr_
  mov dr7, rax
#endif
#ifdef x87
  fld1                              /* leaves the place of its last instruction */
  fldz
  fdivp
  finish 0
#endif
#ifdef ldss
  mov eax, 0x10                     /* the data segment of ring 0 */
  mov ss, eax
#endif
#ifdef div0
  xor ecx, ecx
  div ecx
#endif
#ifdef deep
1: push rax
  jmp 1b
#endif
#ifdef nostk
  xor esp, esp                      /* no stack at all, and the timer comes; a request works all the same */
  mov ecx, 300000000
1: loop 1b
  mov eax, 0x0a6b6f
  mov [r8], eax
  mov rdi, r8
  mov esi, 3
  mov eax, 3
  int 0x80
#endif
#ifdef badstk
  mov rsp, 0xdeadbeefdeadbeef       /* the timer comes */
  mov ecx, 300000000
1: loop 1b
  finish 5
#endif
#ifdef selfmod
  mov word ptr [rip], 0x80cd
#endif
#ifdef loop_
  jmp .
#endif
#ifdef flood
1: mov eax, 77                      /* never ends, and is nearly always in the system */
  int 0x80
  jmp 1b
#endif
#ifdef prints
1: mov rdi, r8                      /* never ends, and is nearly always in the firmware */
  mov esi, 4096
  mov eax, 3
  int 0x80
  jmp 1b
#endif
#ifdef rounds
  mov dword ptr [r8], 0x7f80        /* rounds towards zero, all errors on; x87 with 24 bits */
  ldmxcsr [r8]
  mov dword ptr [r8], 0x0c00
  fldcw [r8]
  std
  finish 0
#endif
#ifdef mark
  mov rax, 0x5a5a5a5a5a5a5a5a       /* everywhere */
  mov edi, 0x88000000
  mov ecx, 0x2C00000 / 8
  rep stosq
  mov rdi, r8
  mov ecx, 0x1000000 / 8
  rep stosq
  vmovdqu ymm0, [r8]
  .irp n, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
  vmovdqa ymm\n, ymm0
  .endr
  fld1
  finish 0
#endif
#ifdef clean
  mov eax, ebx                      /* is there anything of the program before? */
  .irp r, rcx, rbp, r9, r10, r11, r12, r13, r14
  or rax, \r
  .endr
  jnz 1f
  .irp n, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
  vorps ymm0, ymm0, ymm\n
  .endr
  vptest ymm0, ymm0
  jnz 1f
  .macro empty from, to
  mov edi, \from
  mov ecx, (\to - \from) / 8
  xor eax, eax
  repe scasq
  jne 1f
  .endm
  empty 0x82000000, 0x83000000
  empty 0x88000000, 0x8AC00000
  empty 0x81000000, 0x81200000
  empty 0x80001000, 0x801FF000
  empty 0x801FF040, 0x801FF100
  empty 0x801FF210, 0x80200000
  stmxcsr [r8]
  cmp dword ptr [r8], 0x1f80
  jne 1f
  fnstenv [r8]
  cmp word ptr [r8], 0x37f
  jne 1f
  cmp word ptr [r8 + 8], 0xffff
  jne 1f
  finish 7
1: finish 1
#endif
#ifdef keep
/* All registers and flags have a value of their own and stay so for a second or so, through many interrupts of the clock; then one `rep movsb` after the other, of 14 MiB: long enough for an interrupt in the middle of each. 7: all is as it must be; 1 to 4: what is not */
here: .equ OUT, here + 0x2000000      /* the output */
  mov ecx, 0x10000000
  .set k, 0
  .irp r, rax, rdx, rbx, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15
  .set k, k + 1
  mov \r, 0x0102040810204080 * k + 0x8000000000000000
  .endr
  .irp n, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
  vmovdqu ymm\n, [rip + pattern + 32 * \n]
  .endr
  mov esp, 0x89000000
  push 0x244ed7                     /* as at `script`: with the direction down, nested task, alignment, ID */
  popfq
  mov rsp, 0x7766554433221100
1: lea rcx, [rcx - 1]               /* changes no flag; nor does jrcxz */
  jrcxz 2f
  jmp 1b
2: mov [rip + OUT], rsp
  mov esp, 0x89000000
  pushfq
  .set k, 0
  .irp r, rax, rdx, rbx, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15
  .set k, k + 1
  mov [rip + OUT + 8 * k], \r
  .endr
  .irp n, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
  vmovdqu [rip + OUT + 128 + 32 * \n], ymm\n
  .endr
  pop rax
  push 2
  popfq
  cmp rax, 0x244ed7
  jne bad1
  mov rax, 0x7766554433221100
  cmp [rip + OUT], rax
  jne bad2
  mov rcx, 0x0102040810204080
  mov rax, 0x8000000000000000
  lea rbx, [rip + OUT]
  mov edx, 14
3: add rax, rcx
  add rbx, 8
  cmp [rbx], rax
  jne bad2
  dec edx
  jnz 3b
  lea rsi, [rip + pattern]
  lea rdi, [rip + OUT + 128]
  mov ecx, 64
  repe cmpsq
  jne bad3
  /* the long moves */
  mov edi, 0x88000000
  mov ecx, 0xE00000 / 8
  mov rax, 0x9E3779B97F4A7C15
  mov rdx, rax
4: mov [rdi], rax
  add rax, rdx
  add rdi, 8
  dec ecx
  jnz 4b
  mov r9d, 2
5: mov edi, 0x82000000              /* zeros first: what a move leaves out is seen */
  mov ecx, 0xE00000 / 8
  xor eax, eax
  rep stosq
  mov esi, 0x88000000
  mov edi, 0x82000000
  mov ecx, 0xE00000
  rep movsb
  mov eax, 0x88E00000
  cmp rsi, rax
  jne bad4
  mov eax, 0x82E00000
  cmp rdi, rax
  jne bad4
  test rcx, rcx
  jnz bad4
  mov esi, 0x88000000
  mov edi, 0x82000000
  mov ecx, 0xE00000 / 8
  repe cmpsq
  jne bad4
  dec r9d
  jnz 5b
  finish 7
bad1: finish 1
bad2: finish 2
bad3: finish 3
bad4: finish 4
pattern:
  .set k, 1
  .rept 64
  .quad k * 0x9E3779B97F4A7C15
  .set k, k + 1
  .endr
#endif
#ifdef flushes
/* writes block 84104, flushes, writes 84105, flushes, reads 84000: prints the five answers, then `z` if what was read begins with 8 bytes 0, else `d` */
.macro ask k a b
  mov eax, \k
  mov edi, \a
  lea rsi, [r12 + \b]
  int 0x80
  add al, '0'
  mov [rbx], al
  inc rbx
.endm
  mov r12, r8
  lea rbx, [r8 + 2048]
  mov dword ptr [r12], 0x31313131
  ask 2 84104 0
  ask 5 0 0
  ask 2 84105 0
  ask 5 0 0
  ask 1 84000 512
  cmp qword ptr [r12 + 512], 1
  sbb eax, eax
  and eax, 'z' - 'd'
  add eax, 'd'
  mov word ptr [rbx], ax
  mov byte ptr [rbx + 1], 10
  mov eax, 3
  lea rdi, [r12 + 2048]
  mov esi, 7
  int 0x80
#endif
#ifndef script
  finish 0
#endif
