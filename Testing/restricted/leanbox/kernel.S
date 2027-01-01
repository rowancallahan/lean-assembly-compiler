/* The system around the program: start, run it, ask `decide` (nano's code for
   ../Box/Program.lean), carry out what it says. It does no checking of its own. */
#define WINDOW 0x80400000
#define WINSIZE 0x10000
#define WORK 0x81000000
#define WORKTOP 0x82000000
#define SLICE 10000000             /* one second */
    .option norvc
    .option norelax
    .section .text.start, "ax"
    .globl _start
_start:
    la t0, panic
    csrw mtvec, t0                 /* a trap in our own code ends everything */
    csrr t0, mhartid
    bnez t0, panic                 /* one hart only */
    csrr t0, pmpcfg0
    bnez t0, panic                 /* the PMP is as after a reset */
    csrr t0, pmpcfg2
    bnez t0, panic
    call blk_init                  /* s11 = number of blocks; stays */
    la s0, P                       /* pc = window start, sp = window end, others 0 */
    li t0, WINDOW
    sd t0, 0(s0)
    li t0, WINDOW + WINSIZE
    sd t0, 16(s0)
run:
    mv a0, s0
    li a1, WINDOW
    li a2, WINDOW + WINSIZE
    li a3, SLICE
    call down
    la t0, panic
    csrw mtvec, t0
    li t0, 8                       /* ecall from User */
    bne a0, t0, killed
    /* the input of `decide` */
    la s1, inbuf
    li t0, WINDOW
    sd t0, 0(s1)
    li t0, WINSIZE
    sd t0, 8(s1)
    sd s11, 16(s1)
    ld t0, 136(s0)                 /* a7: the number */
    sd t0, 40(s1)
    ld t0, 80(s0)
    sd t0, 48(s1)
    ld t0, 88(s0)
    sd t0, 56(s1)
    ld t0, 96(s0)
    sd t0, 64(s1)
    la t0, rights                  /* reads, writes, then the ranges */
    ld t1, 0(t0)
    sd t1, 24(s1)
    ld t2, 8(t0)
    sd t2, 32(s1)
    add t1, t1, t2
    slli t1, t1, 1                 /* words of the ranges */
    addi t0, t0, 16
    addi t2, s1, 72
1:  beqz t1, 2f
    ld t3, 0(t0)
    sd t3, 0(t2)
    addi t0, t0, 8
    addi t2, t2, 8
    addi t1, t1, -1
    j 1b
2:  mv a0, s1
    sub a1, t2, s1                 /* length of the input */
    li a2, WORK
    la a3, outbuf
    mv s2, sp
    li sp, WORKTOP
    call decide
    mv sp, s2
    bnez a0, panic                 /* out of memory */
    li t0, 24
    bne a1, t0, panic
    la t0, outbuf
    ld t1, 0(t0)                   /* kind */
    ld s3, 8(t0)
    ld s4, 16(t0)
    beqz t1, answer
    li t2, 1
    beq t1, t2, print
    li t2, 2
    beq t1, t2, read
    li t2, 3
    beq t1, t2, write
    li t2, 4
    beq t1, t2, stop
    j panic
answer:                            /* s3 = the answer */
    sd s3, 80(s0)
    ld t0, 0(s0)
    addi t0, t0, 4                 /* go on after the ecall */
    sd t0, 0(s0)
    j run
print:                             /* s3 = offset, s4 = length */
    li t0, WINDOW
    add a0, t0, s3
    mv a1, s4
    call putn
    mv s3, s4
    j answer
read:                              /* s3 = block, s4 = offset */
    li a0, 0
    mv a1, s3
    call blk_io
    bnez a0, eio
    li t0, WINDOW
    add a0, t0, s4
    la a1, blockbuf
    call copy512
    li s3, 0
    j answer
write:
    li t0, WINDOW
    add a1, t0, s4
    la a0, blockbuf
    call copy512
    li a0, 1
    mv a1, s3
    call blk_io
    bnez a0, eio
    li s3, 0
    j answer
eio:
    li s3, -5
    j answer
copy512:                           /* a0 = to, a1 = from */
    li t0, 512
1:  lbu t1, 0(a1)
    sb t1, 0(a0)
    addi a0, a0, 1
    addi a1, a1, 1
    addi t0, t0, -1
    bnez t0, 1b
    ret
stop:                              /* exit: the code is the program's a0 */
    la a0, s_exit
    call puts
    ld a0, 80(s0)
    call puthex
    li a0, 0
    j finish
killed:                            /* a0 = cause */
    mv s5, a0
    la a0, s_killed
    call puts
    mv a0, s5
    call puthex
    li a0, 0
    j finish
    .balign 4
    .globl panic
panic:
    la a0, s_panic
    call puts
    csrr a0, mcause
    call puthex
    csrr a0, mepc
    call puthex
    li a0, 1
    .globl finish
finish:                            /* leave QEMU: a0 = 0 passed, else failed */
    li t0, 0x100000
    li t1, 0x5555
    beqz a0, 1f
    li t1, 0x13333
1:  sw t1, 0(t0)
2:  j 2b
    .section .rodata
s_exit:   .asciz "\nbox: program exit "
s_killed: .asciz "\nbox: program stopped, cause "
s_panic:  .asciz "\nbox: PANIC "
    .balign 8
rights:                            /* may read blocks 0..7, may write blocks 4..5 */
    .dword 1, 1
    .dword 0, 8
    .dword 4, 2
    .text
    .balign 4
decide:
    .incbin DECIDE
    .section .bss
    .balign 8
P:      .skip 400
inbuf:  .skip 2120                 /* 72 and room for 128 ranges */
outbuf: .skip 64
    .globl blockbuf
    .balign 8
blockbuf: .skip 512
    .skip 4096
    .section .window, "ax"
    .incbin GUEST
