/* SPDX-License-Identifier: GPL-2.0-only
   Poisoner: fills OUTPUT(16MiB) and data/bss/heap/stack window with a 1-byte
   pattern (low byte of rsi length word... no: pattern passed in via input word),
   sets all GP + xmm/ymm + x87 + mxcsr to a recognizable pattern, then exits the
   way chosen. Pattern byte is fixed at assembly time via PAT. */
.intel_syntax noprefix
.set OUT, 0x82000000
.set PAT, 0xAA
.text
.globl _start
_start:
    /* fill OUTPUT 16 MiB with PAT */
    mov rdi, OUT
    mov rcx, 0x1000000
    mov al, PAT
    rep stosb
    /* fill data/bss/heap region 0x88000000 .. 0x8ABFFFFF (stack lives above, leave top 1MiB) */
    mov rdi, 0x88000000
    mov rcx, 0x02B00000
    mov al, PAT
    rep stosb
    /* set vector state: broadcast PAT pattern into ymm0..ymm15 */
    mov rax, 0xAAAAAAAAAAAAAAAA
    movq xmm0, rax
    vpbroadcastq ymm0, xmm0
    vmovapd ymm1, ymm0
    vmovapd ymm2, ymm0
    vmovapd ymm3, ymm0
    vmovapd ymm4, ymm0
    vmovapd ymm5, ymm0
    vmovapd ymm6, ymm0
    vmovapd ymm7, ymm0
    vmovapd ymm8, ymm0
    vmovapd ymm9, ymm0
    vmovapd ymm10, ymm0
    vmovapd ymm11, ymm0
    vmovapd ymm12, ymm0
    vmovapd ymm13, ymm0
    vmovapd ymm14, ymm0
    vmovapd ymm15, ymm0
    /* set GP regs to pattern */
    mov rax, 0xAAAAAAAAAAAAAAAA
    mov rbx, rax
    mov rcx, rax
    mov rdx, rax
    mov rbp, rax
    mov r8, rax
    mov r9, rax
    mov r10, rax
    mov r11, rax
    mov r12, rax
    mov r13, rax
    mov r14, rax
    mov r15, rax
    /* finish(0) */
    xor eax, eax
    xor edi, edi
    int 0x80
    ud2
