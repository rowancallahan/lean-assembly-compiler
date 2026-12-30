/* SPDX-License-Identifier: GPL-2.0-only
   The commands on files, as processes of the sandbox: this piece asks the system for blocks and carries out the records of files/nano/change.lean. Every decision is made by nano programs: change, path (what a name means), fat, dir, list.
   It runs in ring 3 with the rights that were typed. A mistake here can damage the workspace, and nothing else.
   One command for each file: WHAT is save, add, touch, rm, mv, mkdir, rmdir, cp, cat or ls. The workspace is the first space of `w:`, for cat and ls the first of `r:`.
   At the start (SANDBOX.md): rdi the words, a 0 behind each, rsi their length. int 0x80 changes rax only; a nano program changes everything. */
.intel_syntax noprefix
.set mRights, 0x801FF100      /* how many to read, how many to write, 8 spaces to read, 8 to write */
.set mOut,    0x82000000      /* what a nano program gives */
.set mIn,     0x82400000      /* what it gets: at most 1 MiB */
.set mOne,    0x82600000      /* one block */
.set mNew,    0x82700000      /* the content */
.set mNames,  0x82900000      /* how many names in one byte, then the names, 11 bytes each */
.set mV,      0x82F00000      /* our numbers; our stack ends here */
.set mWork,   0x88000000
.set mEnd,    0x8AC00000
.set vFirst, 0                /* mV + ..: first block of the workspace, how many it has, length of the content, where to go on after a nano program, our stack, the words, their end */
.set vCount, 8
.set vLong, 16
.set vBack, 24
.set vStack, 32
.set vWord, 40
.set vLast, 48
.set vName, 56                /* which name of a path */
.set vWrote, 64               /* 1 as soon as a block was written */
.set vNew, 72                 /* touch: 1 if the second try is made */
.set mMost, 900000
.set mFull, 1048576
.macro say text
  lea rdi, [rip + \text]
  jmp fail
.endm
.text
start:
  mov ebx, mV
  mov rsp, rbx
  mov [rbx + vWord], rdi
  add rsi, rdi
  mov [rbx + vLast], rsi
  mov edx, mRights
#if defined(IS_cat) || defined(IS_ls)
  cmp qword ptr [rdx], 0
  je norights
  mov rax, [rdx + 16]
  mov rcx, [rdx + 24]
#else
  cmp qword ptr [rdx + 8], 0
  je norights
  mov rax, [rdx + 144]
  mov rcx, [rdx + 152]
#endif
  mov [rbx + vFirst], rax
  mov [rbx + vCount], rcx
  call path                         /* the first word */
#if defined(IS_cat) || defined(IS_cp) || defined(IS_ls)
  call once
#endif
#if defined(IS_cat)
  call contents
  mov edi, mNew
  mov rsi, [rbx + vLong]
  call print
  jmp good
#elif defined(IS_ls)
  lea rcx, [rip + dir_code]
  call ask
  lea rsi, [rsi - 1]                /* the entries without the 2 */
  cmp rsi, mFull
  ja toolong
  push rsi
  mov rcx, rsi
  mov esi, mOut + 1
  mov edi, mIn
  rep movsb
  pop rsi
  lea rcx, [rip + list_code]
  call nano
  mov edi, mOut
  call print
  jmp good
#elif defined(IS_cp)
  call contents
  call path
  xor eax, eax
#elif defined(IS_save) || defined(IS_add)
  mov rsi, [rbx + vWord]             /* the other words, a space between them and a new line at the end */
  mov rcx, [rbx + vLast]
  sub rcx, rsi
  mov [rbx + vLong], rcx
  mov edi, mNew
1: test rcx, rcx
  jz 3f
  lodsb
  test al, al
  jnz 2f
  mov al, 32
  cmp rcx, 1
  jne 2f
  mov al, 10
2: stosb
  dec rcx
  jmp 1b
3:
#ifdef IS_add
  mov eax, 1
#else
  xor eax, eax
#endif
#elif defined(IS_touch)
  mov eax, 1                        /* add nothing; if that is not possible, save nothing: an old file is never emptied */
#elif defined(IS_rm)
  mov eax, 2
#elif defined(IS_mv)
  mov esi, mNames                    /* the old name stays at mNames + 4096 */
  mov edi, mNames + 4096
  mov ecx, 2816
  rep movsb
  call path
  mov esi, mNames
  mov edi, mNames + 4096
  movzx ecx, byte ptr [rsi]
  cmp cl, [rdi]
  jne elsewhere
  imul ecx, ecx, 11
  mov edx, ecx
  sub ecx, 10                       /* the number and all names but the last must be the same */
  repe cmpsb
  jne elsewhere
  mov ecx, 11                       /* the new name goes behind the old path */
  mov edi, mNames + 4096 + 1
  add rdi, rdx
  rep movsb
  mov esi, mNames + 4096
  mov edi, mNames
  mov ecx, 2828
  rep movsb
  mov eax, 3
#elif defined(IS_mkdir)
  mov eax, 4
#elif defined(IS_rmdir)
  mov eax, 5
#else
#error which command?
#endif
#if !defined(IS_cat) && !defined(IS_ls)
/* ---- one operation, its number in eax, in rounds. The first state: 64 numbers of 4 bytes, and the names */
change:
  mov ebx, mV
  mov r9d, eax
  mov eax, 5                        /* before anything is written: does this disk say when a block is really there? */
  int 0x80
  test rax, rax
  jnz noflush
begin:
  mov edi, mIn
  xor eax, eax
  mov ecx, 32
  rep stosq
  mov edi, mIn
  mov rax, [rbx + vCount]
  mov rcx, rax
  shr rcx, 32
  jnz toolong
  mov [rdi + 4], eax
  mov rax, [rbx + vLong]
  mov [rdi + 8], eax
  mov esi, mNames
  lodsb
  movzx eax, al
  mov [rdi + 12], eax
  mov [rdi + 188], r9d
  add edi, 256
  imul ecx, eax, 11
  cmp r9d, 3
  jne 1f
  add ecx, 11
1: lea esi, [ecx + 256]
  push rsi
  mov esi, mNames + 1
  rep movsb
  pop rsi
round:
  lea rcx, [rip + change_code]
  call nano
  mov ebp, mOut
  lea r14, [rbp + rsi]              /* the end of the records */
  mov ecx, [rbp]                    /* the length of the state */
  add rbp, 4
  cmp rcx, mFull
  ja broken
  mov rsi, rbp
  mov edi, mIn
  add rbp, rcx                      /* rbp: the next record */
  rep movsb
  mov r12, rdi                      /* r12: where the next answer goes */
record:
  cmp rbp, r14
  jb 1f
  mov esi, r12d                     /* no more: the next round */
  sub esi, mIn
  jmp round
1: mov r8d, [rbp]                   /* a, b, c and the kind */
  mov r9d, [rbp + 4]
  mov r10d, [rbp + 8]
  mov eax, [rbp + 12]
  add rbp, 16
  cmp eax, 1
  je read
  cmp eax, 2
  je write
  cmp eax, 3
  je fresh
  cmp eax, 4
  je flush
  cmp eax, 5
  je over
  cmp eax, 6
  je both
  jmp broken
read:                               /* 1: block a goes behind the state */
  cmp r12d, mIn + mFull - 512
  ja broken
  mov rdi, r8
  mov rsi, r12
  call get
  add r12, 512
  jmp record
write:                              /* 2: block a, its bytes follow */
  mov rdi, r8
  mov rsi, rbp
  call out
  add rbp, 512
  jmp record
fresh:                              /* 3: block a from byte b of the content on */
  mov r11, r9
  xor r10d, r10d
  jmp fill
both:                               /* 6: block a: c bytes of block b, then the content from its beginning */
  cmp r10d, 512
  ja broken
  mov rdi, r9
  mov esi, mOne
  call get
  xor r11d, r11d
fill:                               /* mOne from byte r10 on gets the content from r11 on, and zeros behind its end */
  mov edi, mOne
  add rdi, r10
  mov ecx, 512
  sub ecx, r10d
  mov edx, mNew
1: jrcxz 3f
  xor eax, eax
  cmp r11, [rbx + vLong]
  jae 2f
  mov al, [rdx + r11]
2: stosb
  inc r11
  dec ecx
  jmp 1b
3: mov rdi, r8
  mov esi, mOne
  call out
  jmp record
flush:                              /* 4 */
  mov eax, 5
  int 0x80
  test rax, rax
  jnz unsure
  jmp record
over:                               /* 5: a is 0, or the number of the reason */
  test r8d, r8d
  jz good
  cmp r8d, 6
  ja broken
#ifdef IS_touch
  cmp r8d, 3                        /* no such file: it is a new one */
  jne 1f
  cmp qword ptr [rbx + vNew], 0
  jne 1f
  mov qword ptr [rbx + vNew], 1
  xor r9d, r9d
  jmp begin
1:
#endif
  lea rdx, [rip + reasons]
  movsxd rdi, dword ptr [rdx + 4 * r8 - 4]
  add rdi, rdx
  jmp fail
#endif
/* ---- the system: block rdi of the workspace to or from rsi */
/* Every answer but 0 means: not done. 1: no right to it, 2: the disk reports an error. Then nothing more is written, so the disk is as after a power cut at this place */
.macro block request
  cmp rdi, [rbx + vCount]
  jae broken
  add rdi, [rbx + vFirst]
  mov eax, \request
  int 0x80
  test rax, rax
.endm
get:
  block 1
  jnz 1f
  ret
1:
#if !defined(IS_cat) && !defined(IS_ls)
  cmp qword ptr [rbx + vWrote], 0
  jne unsure
#endif
  cmp rax, 1
  je refused
  jmp diskbad
#if !defined(IS_cat) && !defined(IS_ls)
out:
  block 2
  jnz 1f
  mov qword ptr [rbx + vWrote], 1
  ret
1: cmp qword ptr [rbx + vWrote], 0
  jne unsure
  cmp rax, 1
  je refused
  jmp unsure                        /* nobody knows whether this one is there */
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
/* ---- the next word is a path: mNames. nano's path wants to know the volumes: one, which is good */
path:
  mov rsi, [rbx + vWord]
  mov rcx, [rbx + vLast]
  cmp rsi, rcx
#ifdef IS_ls
  jae 2f                            /* no word: the root */
#else
  jae usage
#endif
  mov edi, mIn + 16
1: lodsb
  stosb
  test al, al
  jnz 1b
  mov [rbx + vWord], rsi
  dec rdi                           /* without the 0 */
#ifdef IS_ls
  cmp byte ptr [rdi - 1], 47
  je 3f
  jmp 4f
2: mov edi, mIn + 16
4: mov al, 47
  stosb
3:
#endif
  mov esi, edi
  sub esi, mIn
  mov edi, mIn
  mov rax, 0xFFFF000002000101       /* one volume: read; 512 bytes; as many sectors as there can be */
  mov [rdi], rax
  mov rax, 0x000000000200FFFF       /* the same, as the disk says it: 512, and 0 sectors */
  mov [rdi + 8], rax
  lea rcx, [rip + path_code]
  call nano
  test rsi, rsi
  jz noname
  mov esi, mOut
  cmp byte ptr [rsi], 1
  jne noname
#if defined(IS_ls)
#elif defined(IS_mkdir) || defined(IS_rmdir) || defined(IS_mv)
  cmp byte ptr [rsi + 3], 0         /* a / at the end does no harm, but / alone is no name */
  je noname
#else
  cmp byte ptr [rsi + 2], 0
  jne noname
#endif
  add rsi, 3
  mov edi, mNames
  mov ecx, 2806
  rep movsb
  ret
#if defined(IS_cat) || defined(IS_cp) || defined(IS_ls)
/* ---- each name of the path must stand exactly once in its directory; which of two it is, nobody could see. The path is kept at mNames + 4096 */
once:
  mov esi, mNames
  mov edi, mNames + 4096
  mov ecx, 2816
  rep movsb
  mov dword ptr [rbx + vName], 0
1: mov eax, [rbx + vName]
  mov esi, mNames + 4096
  mov edi, mNames
  mov ecx, 2816
  rep movsb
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
  rep movsb
  pop rcx
  lea r8, [rcx + 11]
  mov esi, mOut + 1
  rep movsb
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
  rep movsb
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
1: lodsb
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
#if !defined(IS_cat) && !defined(IS_ls)
noflush: say t_noflush
unsure: say t_unsure
#endif
diskbad: say t_disk
usage: say t_usage
noname: say t_name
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
elsewhere: say t_else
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
t_refused: .ascii "the system refused: the workspace must be in r: and in w:\n"
t_refused_end:
.balign 4
#include "reasons.inc"
.macro code name
.balign 16
\name\()_code: .incbin "\name\().x86"
.endm
#if !defined(IS_cat) && !defined(IS_ls)
code change
#endif
code path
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
