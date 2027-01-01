/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* The system around the programs: start a program, run it, ask `decide` (nano's code for
   ../restricted/Box/Program.lean), carry out what it says. It does no checking of its own.
   The program's registers: x17 the request, x10 x11 x12 its words, x10 the answer.
   x19: next program. x21 x22: the decision's two words. (nano's code keeps x19..x29.) */
#include "box.h"
    .section .text.start, "ax"
    .globl _start
_start:
    msr daifset, #0xf                  /* no interrupt ever reaches our own code */
    msr spsel, #1
    adrp x0, stacktop
    add x0, x0, :lo12:stacktop
    mov sp, x0
    bl box_start
    bl blk_init                        /* x0 = number of blocks */
    ldr x1, =blocks
    str x0, [x1]
    mov x19, #0
next:
    ldr x0, =nprogs
    ldr x0, [x0]
    cmp x19, x0
    b.eq done
    mov x0, x19
    bl box_new
    add x19, x19, #1
run:
    bl box_run
    cmp x0, #1
    b.eq timer
    b.hi fault
    ldr x0, =inbuf                     /* it holds P: nothing to copy */
    mov x1, #inlen
    ldr x2, =WORK
    ldr x3, =outbuf
    ldr x4, =WORKTOP
    bl decide
    cbnz x0, panic                     /* out of memory */
    cmp x1, #24
    b.ne panic
    ldr x0, =outbuf
    ldp x1, x21, [x0]                  /* kind, first word */
    ldr x22, [x0, #16]
    cbz x1, answer
    cmp x1, #1
    b.eq print
    cmp x1, #2
    b.eq read
    cmp x1, #3
    b.eq write
    cmp x1, #4
    b.eq stop
    b panic
answer:                                /* x21 = the answer. svc has already moved pc on */
    ldr x0, =P
    str x21, [x0, #80]
    b run
print:                                 /* x21 = offset, x22 = length */
    ldr x0, =WINDOW
    add x0, x0, x21
    mov x1, x22
    bl putn
    mov x21, x22
    b answer
read:                                  /* x21 = block, x22 = offset */
    mov x0, #0
    mov x1, x21
    bl blk_io
    cbnz x0, eio
    ldr x0, =WINDOW
    add x0, x0, x22
    ldr x1, =blockbuf
    bl copy512
    mov x21, #0
    b answer
write:
    ldr x1, =WINDOW
    add x1, x1, x22
    ldr x0, =blockbuf
    bl copy512
    mov x0, #1
    mov x1, x21
    bl blk_io
    cbnz x0, eio
    mov x21, #0
    b answer
eio:
    mov x21, #-5
    b answer
copy512:                               /* x0 = to, x1 = from */
    mov x2, #512
1:  ldrb w3, [x1], #1
    strb w3, [x0], #1
    subs x2, x2, #1
    b.ne 1b
    ret

/* How each program ended, one line: "[end exit X]", "[end timer X]", "[end fault X]". */
stop:
    ldr x21, =P
    ldr x21, [x21, #80]
    ldr x0, =s_exit
    b say
timer:
    mov x21, #0
    ldr x0, =s_timer
    b say
fault:
    ldr x21, =P
    ldr x21, [x21, #P_ESR]
    ldr x0, =s_fault
say:                                   /* x0 = 12 bytes, x21 = a number */
    mov x1, #12
    bl putn
    ldr x2, =hexbuf
    mov x3, #0
1:  lsr x4, x21, #60
    lsl x21, x21, #4
    add x5, x4, #'0'
    add x6, x4, #('a' - 10)
    cmp x4, #10
    csel x5, x5, x6, lo
    strb w5, [x2, x3]
    add x3, x3, #1
    cmp x3, #16
    b.ne 1b
    mov x0, x2
    mov x1, #18                        /* 16 digits, "]\n" */
    bl putn
    b next
done:
    mov x0, #0
    b finish
    .ltorg
    .section .rodata
s_exit:  .ascii "\n[end exit  "
s_timer: .ascii "\n[end timer "
s_fault: .ascii "\n[end fault "

    .text
    .balign 4
decide:
    .incbin DECIDE

    .data
hexbuf: .ascii "0000000000000000]\n"
    .balign 16
    .skip 8                            /* so that P is 16-aligned: sp of EL1 points to it */
    .globl P, inbuf
inbuf:                                 /* the input of `decide`, as Box/Program.lean says */
    .quad WINDOW, WINSIZE
blocks: .quad 0                        /* set once, at the start */
    .quad 1, 1                         /* how many ranges to read, to write */
P:  .skip 400
    .quad 0, 8                         /* may read blocks 0..7 */
    .quad 4, 2                         /* may write blocks 4..5 */
    .equ inlen, . - inbuf
    .section .bss
    .balign 16
outbuf: .skip 64
    .globl blockbuf
blockbuf: .skip 512
    .skip 4096
stacktop:
