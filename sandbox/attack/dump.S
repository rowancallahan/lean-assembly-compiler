/* SPDX-License-Identifier: GPL-2.0-only
   Entry-and-after-request state dumper. Captures full ring-3 visible state into
   OUTPUT and exfiltrates it to writable disk blocks (block = write[0].first + k).
   Raw flat binary, loaded at 0x80000000, _start is first byte.
   Layout of each 2KiB capture record (4 blocks):
     +0    16 GP regs rax,rcx,rdx,rbx,rsp,rbp,rsi,rdi,r8..r15 (orig at entry)
     +128  rflags
     +136  cs,ds,es,fs,gs,ss (zero-extended to 8 bytes each)
     +184  xcr0 (eax@184, edx@188)
     +192  spare
     +256  fxsave area (512 bytes: x87 st0-7, mm0-7, xmm0-15, mxcsr)
     +1024 xsave area (up to ~832 bytes: incl ymm hi) */
.intel_syntax noprefix
.set OUT, 0x82000000
.text
.globl _start
_start:
    /* store orig rax at OUT+0 via moffs (no scratch needed) */
    .byte 0x48, 0xA3
    .quad OUT
    mov rax, OUT
    mov [rax+8],  rcx
    mov [rax+16], rdx
    mov [rax+24], rbx
    mov [rax+32], rsp        /* original rsp (nothing pushed yet) */
    mov [rax+40], rbp
    mov [rax+48], rsi
    mov [rax+56], rdi
    mov [rax+64], r8
    mov [rax+72], r9
    mov [rax+80], r10
    mov [rax+88], r11
    mov [rax+96], r12
    mov [rax+104], r13
    mov [rax+112], r14
    mov [rax+120], r15
    pushfq
    pop rcx
    mov [rax+128], rcx
    xor rcx, rcx
    mov cx, cs
    mov [rax+136], rcx
    xor rcx, rcx
    mov cx, ds
    mov [rax+144], rcx
    xor rcx, rcx
    mov cx, es
    mov [rax+152], rcx
    xor rcx, rcx
    mov cx, fs
    mov [rax+160], rcx
    xor rcx, rcx
    mov cx, gs
    mov [rax+168], rcx
    xor rcx, rcx
    mov cx, ss
    mov [rax+176], rcx
    /* xgetbv XCR0 */
    mov r11, rax
    xor rcx, rcx
    xgetbv
    mov [r11+184], eax
    mov [r11+188], edx
    /* fxsave (16-aligned at OUT+256) */
    fxsave [r11+256]
    /* xsave avx state (64-aligned at OUT+1024) */
    mov eax, 7
    xor edx, edx
    xsave [r11+1024]
    mov rax, r11
capture_done:
    /* write 4 blocks OUT+0..OUT+0x600 to disk blocks W, W+1, W+2, W+3
       where W = RIGHTS->write[0].first (RIGHTS at 0x801FF100, write[0].first @ +144) */
    mov rcx, 0x801FF100
    mov r10, [rcx+144]       /* W */
    /* block W */
    mov rax, 2
    mov rdi, r10
    mov rsi, OUT+0x000
    int 0x80
    mov rax, 2
    lea rdi, [r10+1]
    mov rsi, OUT+0x200
    int 0x80
    mov rax, 2
    lea rdi, [r10+2]
    mov rsi, OUT+0x400
    int 0x80
    mov rax, 2
    lea rdi, [r10+3]
    mov rsi, OUT+0x600
    int 0x80
    /* finish(0) */
    xor eax, eax
    xor edi, edi
    int 0x80
    ud2
