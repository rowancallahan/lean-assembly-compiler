/* SPDX-License-Identifier: GPL-2.0-only
   The commands on files, as processes of the sandbox. rounds.lean does it from the first instruction on: it copies the typed words, lets the nano program say what is wanted (spec/Wanted.lean), asks the system for blocks and carries out the records of files/nano/change.lean. This piece only starts it, says how it ended, and for cat, ls and cp reads the file, with the nano programs fat, dir, once and list.
   It runs in ring 3 with the rights that were typed. A mistake here can damage the workspace, and nothing else.
   One command for each file: WHAT is save, add, touch, rm, mv, mkdir, rmdir, cp, cat or ls. The workspace is the first space of `w:`, for cat and ls the first of `r:`.
   At the start (SANDBOX.md): rdi the words, a 0 behind each, rsi their length. int 0x80 changes rax only; a nano program changes everything. */
.intel_syntax noprefix
.set mTyped,  0x81000000      /* the typed words */
.set mRights, 0x801FF100      /* how many to read, how many to write, 8 spaces to read, 8 to write */
.set mOut,    0x82000000      /* what a nano program gives */
.set mIn,     0x82400000      /* what it gets: at most 1 MiB */
.set mNew,    0x82700000      /* the content */
.set mNames,  0x82900000      /* how many names in one byte, then the names, 11 bytes each */
.set mV,      0x82F00000      /* our numbers; our stack ends here */
.set mWork,   0x88000000
.set mEnd,    0x8AC00000
.set vFirst, 0                /* mV + ..: first block of the workspace, how many it has, length of the content, where to go on after a nano program, our stack, the length of the words */
.set vCount, 8
.set vLong, 16
.set vBack, 24
.set vStack, 32
.set vLast, 48
.set vName, 56                /* which name of a path */
.set vWrote, 64               /* 1 as soon as a block was written */
.set vAgain, 72               /* 1 in the second run of rounds.lean, for cp and touch. 80, 88, 96 and 104 are rounds.lean's own */
.set mMost, 900000
.set mFull, 1048576
.macro say text
  lea rdi, [rip + \text]
  jmp fail
.endm
.macro begin number                 /* the command with this number (files/nano/wanted.lean), with all typed words, from the beginning to the end; then on at `ended` */
  mov edi, mTyped
  mov rsi, [rbx + vLast]
  mov r10d, 16 + \number
  jmp rounds
.endm
#if defined(IS_save)
#define FIRST 0
#elif defined(IS_add)
#define FIRST 1
#elif defined(IS_rm)
#define FIRST 2
#elif defined(IS_mv)
#define FIRST 3
#elif defined(IS_mkdir)
#define FIRST 4
#elif defined(IS_rmdir)
#define FIRST 5
#elif defined(IS_touch)
#define FIRST 6
#elif defined(IS_cp)
#define FIRST 10
#elif defined(IS_cat)
#define FIRST 8
#elif defined(IS_ls)
#define FIRST 9
#else
#error which command?
#endif
.text
start:                              /* these three pieces lie where rounds.lean says: the beginning, GATE and STOP */
  movabs r10, 16 + FIRST
  jmp rounds
.org 0x10
ask_system:                         /* for rounds.lean: the request in rax, then on at r15 */
  int 0x80
  jmp r15
.org 0x18
  jmp ended
/* ---- the end of rounds.lean: r8 is 0, or the reason why not; for 9 rax is the answer of the system and rdx the request. All else is lost */
ended:
  mov ebx, mV
  mov rsp, rbx
  mov ecx, mRights
#if defined(IS_cat) || defined(IS_ls)
  cmp qword ptr [rcx], 0
  je norights
  test r8, r8
  jnz failed
  mov rax, [rcx + 16]               /* they only read: the first space of `r:` */
  mov [rbx + vFirst], rax
  mov rax, [rcx + 24]
  mov [rbx + vCount], rax
#else
  cmp qword ptr [rcx + 8], 0
  je norights
#endif
#if defined(IS_touch)
  cmp r8, 3                         /* `add` nothing found no such file: it is a new one, so `save` nothing. An old file is never emptied. This happens once: `save` does not end with 3 */
  jne 1f
  cmp qword ptr [rbx + vAgain], 0
  jne 1f
  inc qword ptr [rbx + vAgain]
  begin 0
1:
#endif
  test r8, r8
  jnz failed
#if defined(IS_cp)
  cmp qword ptr [rbx + vAgain], 0
  jne good
  inc qword ptr [rbx + vAgain]
  call once                         /* the first name is in mNames */
  call contents
  begin 7
#elif defined(IS_cat)
  call once
  call contents
  mov edi, mNew
  mov rsi, [rbx + vLong]
  call print
#elif defined(IS_ls)
  call once
  lea rcx, [rip + dir_code]
  call ask
  lea rsi, [rsi - 1]                /* the entries without the 2 */
  cmp rsi, mFull
  ja toolong
  push rsi
  mov rcx, rsi
  mov esi, mOut + 1
  mov edi, mIn
  call copy
  pop rsi
  lea rcx, [rip + list_code]
  call nano
  mov edi, mOut
  call print
#endif
  jmp good
failed:                             /* r8: see rounds.lean */
  cmp r8, 9
  je unable
  cmp r8, 15
  ja broken
  lea rdx, [rip + reasons]
  movsxd rdi, dword ptr [rdx + 4 * r8 - 4]
  add rdi, rdx
  jmp fail
unable:                             /* the system answered rax to request r2: nothing more was written */
  cmp qword ptr [rbx + vWrote], 0
  jne unsure
  cmp rax, 1
  je refused
  cmp rdx, 1
  je diskbad
  jmp unsure                        /* nobody knows whether this block is there */
/* ---- the system: block rdi of the workspace to or from rsi */
/* Every answer but 0 means: not done. 1: no right to it, 2: the disk reports an error. Then nothing more is written, so the disk is as after a power cut at this place */
#if defined(IS_cat) || defined(IS_cp) || defined(IS_ls)
get:                                /* only before anything is written */
  cmp rdi, [rbx + vCount]
  jae broken
  add rdi, [rbx + vFirst]
  mov eax, 1
  int 0x80
  test rax, rax
  jnz 1f
  ret
1: cmp rax, 1
  je refused
  jmp diskbad
#endif
print:                              /* rsi bytes at rdi */
  mov r13, rsi
1: test r13, r13
  jz 2f
  mov esi, 4096
  cmp r13, rsi
  cmovb rsi, r13
  mov eax, 3
  int 0x80
  test rax, rax
  jnz refused
  add rdi, rsi
  sub r13, rsi
  jmp 1b
2: ret
/* ---- rcx bytes from rsi to rdi, which must not overlap; rsi and rdi are behind them at the end, rcx is 0, r9 is lost. No `rep movsb`: an interrupt can come in its middle, and the theorems (code/Crossing.lean) speak only of interrupts between two instructions; build.sh looks that there is none */
copy:
  cmp rcx, 8
  jb 2f
1: mov r9, [rsi]
  mov [rdi], r9
  add rsi, 8
  add rdi, 8
  sub rcx, 8
  cmp rcx, 8
  jae 1b
2: test rcx, rcx
  jz 3f
  mov r9b, [rsi]
  mov [rdi], r9b
  inc rsi
  inc rdi
  dec rcx
  jmp 2b
3: ret
/* ---- a nano program: its code at rcx, rsi bytes at mIn. It gives rsi bytes at mOut */
nano:
  mov ebx, mV
  pop qword ptr [rbx + vBack]
  mov [rbx + vStack], rsp
  mov edi, mIn
  mov edx, mWork
  mov r8d, mOut
  mov eax, mEnd
  mov rsp, rax
  lea r15, [rip + 1f]
  jmp rcx
1: mov ebx, mV
  mov rsp, [rbx + vStack]
  cmp rdi, 1                        /* 1: nothing came out */
  ja toolong
  jmp [rbx + vBack]
#if defined(IS_cat) || defined(IS_cp) || defined(IS_ls)
/* ---- each name of the path must stand exactly once in its directory; which of two it is, nobody could see. The path is kept at mNames + 4096 */
once:
  mov esi, mNames
  mov edi, mNames + 4096
  mov ecx, 2816
  call copy
  mov dword ptr [rbx + vName], 0
1: mov eax, [rbx + vName]
  mov esi, mNames + 4096
  mov edi, mNames
  mov ecx, 2816
  call copy
  mov edx, mNames
  cmp al, [rdx]
  je 2f
  mov [rdx], al                     /* the directory before name number al */
  lea rcx, [rip + dir_code]
  call ask
  lea ecx, [esi - 1]
  cmp ecx, mFull - 11
  ja toolong
  push rcx
  imul esi, dword ptr [rbx + vName], 11
  add esi, mNames + 4096 + 1
  mov edi, mIn
  mov ecx, 11
  call copy
  pop rcx
  lea r8, [rcx + 11]
  mov esi, mOut + 1
  call copy
  mov rsi, r8
  lea rcx, [rip + once_code]
  call nano
  mov edx, mOut
  cmp byte ptr [rdx], 1
  jne nothing
  inc dword ptr [rbx + vName]
  jmp 1b
2: ret
/* ---- fat and dir: they are asked again and again, each time with one block more. rcx: the code. Afterwards their answer, rsi bytes, is at mOut */
ask:
  push rcx
  mov esi, mNames
  mov edi, mIn
  movzx ecx, byte ptr [rsi]
  imul ecx, ecx, 11
  inc ecx
  call copy
1: mov rsi, rdi
  sub esi, mIn
  mov rcx, [rsp]
  push rdi
  call nano
  pop rdi
  mov edx, mOut
  cmp byte ptr [rdx], 1
  jb nothing
  ja 2f
  cmp edi, mIn + mFull - 516
  ja toolong
  mov eax, [rdx + 1]                /* the number, high byte first */
  mov [rdi], eax
  bswap eax
  lea rsi, [rdi + 4]
  push rsi
  mov edi, eax
  call get
  pop rdi
  add rdi, 512
  jmp 1b
2: pop rcx
  ret
#endif
#if defined(IS_cat) || defined(IS_cp)
contents:                           /* the file at mNames goes to mNew, its length to vLong */
  lea rcx, [rip + fat_code]
  call ask
  mov ebp, mOut
  lea r14, [rbp + rsi]
  movzx r12d, byte ptr [rbp + 1]    /* blocks in a cluster */
  mov eax, [rbp + 2]
  bswap eax
  cmp eax, mMost
  ja toolong
  mov [rbx + vLong], rax
  add rbp, 6
  mov esi, mNew
1: cmp rbp, r14
  jae 3f
  mov edi, [rbp]
  bswap edi
  add rbp, 4
  mov ecx, r12d
2: push rdi
  call get
  pop rdi
  inc rdi
  add rsi, 512
  mov eax, esi                      /* the rest of the last cluster is not wanted */
  sub eax, mNew
  cmp rax, [rbx + vLong]
  jae 3f
  dec ecx
  jnz 2b
  jmp 1b
3: ret
#endif
/* ---- the end */
good:
  xor edi, edi
  jmp exit
fail:                               /* the text at rdi, and status 1 */
  mov ebx, mV
  mov rsp, rbx
  mov rsi, rdi
1: mov al, [rsi]
  inc rsi
  test al, al
  jnz 1b
  sub rsi, rdi
  dec rsi
  call print
  mov edi, 1
exit:
  xor eax, eax
  int 0x80
norights: say t_rights
unsure: say t_unsure
diskbad: say t_disk
nothing: say t_nothing
toolong: say t_long
broken: say t_broken
refused:
  mov eax, 3                        /* not through print, which could come here again */
  lea rdi, [rip + t_refused]
  mov esi, offset t_refused_end - t_refused
  int 0x80
  mov edi, 1
  jmp exit
t_rights: .asciz "no workspace: type r:3 w:3 in front, for example\n"
t_noflush: .asciz "nothing changed: this disk does not say when a block is really written. A power cut could cost the old file and the new one\n"
t_unsure: .asciz "not finished: the disk reports an error. What was there before is there, or what was wanted, nothing in between\n"
#if defined(IS_cat) || defined(IS_ls)
t_disk: .asciz "the disk reports an error\n"
#else
t_disk: .asciz "nothing changed: the disk reports an error\n"
#endif
t_usage: .asciz "a name is missing\n"
t_name: .asciz "this cannot be a name here: up to 8 letters, perhaps a dot and up to 3\n"
t_nothing: .asciz "no such file or directory, or damaged, or a name of it stands twice\n"
t_long: .asciz "too long\n"
t_broken: .asciz "stopped: a record that makes no sense\n"
t_else: .asciz "a file gets another name only in its directory; else: cp, then rm\n"
t_many: .asciz "more words than names\n"
t_deep: .asciz "more than 255 names in a path\n"
t_refused: .ascii "the system refused: the workspace must be in r: and in w:\n"
t_refused_end:
.balign 4
#include "reasons.inc"
.org 0x1000                         /* `AT` in rounds.lean */
rounds: .incbin "rounds.bin"
.macro code name
.balign 16
\name\()_code: .incbin "\name\().x86"
.endm
.org 0x2000                         /* `NANO` in rounds.lean */
code change
#if defined(IS_cat) || defined(IS_cp)
code fat
#endif
#if defined(IS_cat) || defined(IS_cp) || defined(IS_ls)
code dir
code once
#endif
#ifdef IS_ls
code list
#endif
