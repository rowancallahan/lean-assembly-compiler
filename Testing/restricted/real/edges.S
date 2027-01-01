/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* The edges of the drivers: the last block of a 6-block disk, a print of 512 bytes. It goes on
   whatever the answers are, so that a disk error does not end the run. */
    .option norvc
    .option norelax
    .section .text.start, "ax"
    .globl _start
#define CALL(n, ...) li a7, n; __VA_ARGS__; ecall
_start:
    CALL(0x10000, li a0, 0; la a1, buf)            /* read block 0 */
    CALL(64, li a0, 1; la a1, buf; li a2, 512)     /* a full line */
    CALL(0x10001, li a0, 5; la a1, buf)            /* write the last block */
    CALL(0x10000, li a0, 5; la a1, buf)            /* read it back */
    CALL(0x10001, li a0, 4; la a1, buf)
    CALL(93, li a0, 0)
    .section .bss
    .balign 8
buf: .skip 512
