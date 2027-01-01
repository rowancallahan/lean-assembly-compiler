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
    csrw menvcfg, zero             /* ours, not the firmware's */
    jal blk_init                   /* s11 = number of blocks. One word each: nothing moves */
    la t0, blocks
    sd s11, 0(t0)
    la s0, P
run:
    fence.i                        /* the program may have written its own code */
    mv a0, s0
    li a1, WINDOW
    li a2, WINDOW + WINSIZE
    li a3, SLICE
    call predown                   /* three words of history to 0, then `down` */
    la t1, panic
    csrw mtvec, t1
    csrw mstatus, zero             /* as nano's theorem wants it (0xA00000000) */
    li t0, 8                       /* ecall from User */
    bne a0, t0, killed
    la a0, inbuf                   /* it holds P: nothing to copy */
    la a1, inend
    sub a1, a1, a0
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
/* The end. How it ended is QEMU's exit status: the program's own code, 100 + the cause if it
   was stopped, 99 if our code gave up. */
stop:
    ld a0, 80(s0)
    j finish
killed:                            /* a0 = cause */
    addi a0, a0, 100
    j finish
    .balign 4
    .globl panic
panic:
    li a0, 99
    .globl finish
finish:                            /* leave QEMU with status a0 */
    li t0, 0x100000
    li t1, 0x5555                  /* status 0 */
    beqz a0, 1f
    slli a0, a0, 16
    li t1, 0x3333
    or t1, t1, a0
1:  sw t1, 0(t0)
2:  j 2b
    .text
    .balign 4
decide:
    .incbin DECIDE
decide_end:
    .data
    .balign 8
inbuf:                             /* the input of `decide`, as Box/Program.lean says */
    .dword WINDOW, WINSIZE
blocks: .dword 0                   /* set once, at the start */
    .dword 1, 1                    /* how many ranges to read, to write */
P:  .dword WINDOW, 0, WINDOW + WINSIZE     /* pc, x1, x2 = stack */
    .zero 376
    .dword 0, 8                    /* may read blocks 0..7 */
    .dword 4, 2                    /* may write blocks 4..5 */
inend:
    .section .bss
    .balign 8
outbuf: .skip 64
    .globl blockbuf
    .balign 8
blockbuf: .skip 512
    .skip 4096
    .section .window, "ax"
    .incbin GUEST
/* Before the program runs: the three registers that remember what ran before. Last in the code, so
   that nothing else moves. `ra` is the caller's, for `down`. */
    .section .last, "ax"
    .balign 4
predown:
    csrw minstret, zero
    csrw mcause, zero
    csrw mtval, zero
    j down
