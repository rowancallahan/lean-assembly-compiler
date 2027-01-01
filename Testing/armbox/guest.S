/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* The ORDINARY program: it first looks that it got a clean start, then uses every request; a wrong
   answer ends it with code n > 0. The hostile programs are in test.py. */
#include "guest.h"
#define EXPECT(v, n) ldr x1, =(v); mov x2, #(n); cmp x10, x1; b.ne fail
    .section .text.start, "ax"
    .globl _start
_start:
    /* every register is zero: x0..x30 */
    .irp r, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    orr x0, x0, x\r
    .endr
    mrs x1, nzcv                       /* flags */
    orr x0, x0, x1
    mrs x1, tpidr_el0                  /* thread registers */
    orr x0, x0, x1
    mrs x1, tpidrro_el0
    orr x0, x0, x1
    mov x1, sp
    ldr x2, =0x80410000
    eor x1, x1, x2                     /* sp = end of the window */
    orr x0, x0, x1
    mov x2, #77
    cbnz x0, fail
    /* all of the window behind the program is zero */
    ldr x1, =zeros_from
    ldr x2, =0x80410000
1:  ldr x0, [x1], #8
    cbnz x0, dirty
    cmp x1, x2
    b.ne 1b
    SAY(hello, 12); EXPECT(12, 90)
    CALL(0x10000, mov x10, #1; ldr x11, =buf)          /* read an allowed block */
    EXPECT(0, 1)
    CALL(64, mov x10, #1; ldr x11, =buf; mov x12, #16) /* and print its start */
    EXPECT(16, 2)
    CALL(0x10001, mov x10, #4; ldr x11, =buf)          /* copy it to block 4 */
    EXPECT(0, 3)
    CALL(0x10001, mov x10, #1; ldr x11, =buf)          /* may read, not write */
    EXPECT(-13, 4)
    CALL(0x10001, mov x10, #6; ldr x11, =buf)          /* just past the range */
    EXPECT(-13, 5)
    CALL(0x10000, mov x10, #8; ldr x11, =buf)
    EXPECT(-13, 6)
    CALL(0x10000, ldr x10, =1000000; ldr x11, =buf)    /* no such block */
    EXPECT(-22, 7)
    CALL(0x10000, mov x10, #2; ldr x11, =0x80000000)   /* into the system */
    EXPECT(-14, 8)
    CALL(0x10000, mov x10, #2; ldr x11, =0x8040fe01)   /* one byte past the window */
    EXPECT(-14, 9)
    CALL(0x10001, mov x10, #4; ldr x11, =0x80200000)   /* the system's memory to disk */
    EXPECT(-14, 10)
    CALL(64, mov x10, #1; ldr x11, =0x80200000; mov x12, #16)
    EXPECT(-14, 11)
    CALL(1234, mov x10, #0)
    EXPECT(-38, 12)
    CALL(0x10000, mov x10, #4; ldr x11, =buf2)         /* read back what we wrote */
    EXPECT(0, 13)
    ldr x3, =buf
    ldr x4, =buf2
    mov x5, #512
    mov x2, #14
1:  ldrb w6, [x3], #1
    ldrb w7, [x4], #1
    cmp w6, w7
    b.ne fail
    subs x5, x5, #1
    b.ne 1b
    SAY(ok, 8)
    END(0)
dirty:
    mov x2, #78
fail:                                  /* x2 = which check */
    mov x19, x2
    SAY(bad, 5)
    CALL(93, mov x10, x19)
hello: .ascii "guest: hello"
ok:    .ascii "\nALL OK\n"
bad:   .ascii "FAIL\n"
    .ltorg
    .bss
    .balign 16
zeros_from:
buf:   .skip 512
buf2:  .skip 512
