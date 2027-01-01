/* SPDX-License-Identifier: Apache-2.0 */
/* probe_kernel_qc.S: like probe_kernel32.S (32-byte slots), plus (c) - a quiet checker's own
   half: snapshots mstatus/mtvec/mie/pmpcfg0/pmpcfg2/pmpaddr0/pmpaddr1 into QUIET before the loop
   and into QUIET+64 after it, from Machine mode directly (simpler than, and no less faithful
   than, reading them from the QEMU monitor - down()/up() themselves run in M-mode, so M-mode
   CSR reads see exactly what the mechanism leaves behind). The code/data hash (the kernel's own
   image outside the window) is left to the driver script, via the monitor's own `pmemsave`,
   since that needs no help from inside the kernel. TEST, not part of any proof. */
#define WINDOW 0x80400000
#define WINSIZE 0x10000
#define RESULTS 0x81000000
#define DONE 0x81100000
#define QUIET 0x81200000
    .option norvc
    .option norelax
    .section .text.start, "ax"
    .globl _start
_start:
    la t0, panic
    csrw mtvec, t0
    csrr t0, mhartid
    bnez t0, panic
    csrr t0, pmpcfg0
    bnez t0, panic
    csrr t0, pmpcfg2
    bnez t0, panic
    li t0, QUIET
    csrr t1, mstatus
    sd t1, 0(t0)
    csrr t1, mtvec
    sd t1, 8(t0)
    csrr t1, mie
    sd t1, 16(t0)
    csrr t1, pmpcfg0
    sd t1, 24(t0)
    csrr t1, pmpcfg2
    sd t1, 32(t0)
    csrr t1, pmpaddr0
    sd t1, 40(t0)
    csrr t1, pmpaddr1
    sd t1, 48(t0)
    li s0, 0                       /* index */
    la s1, P
loop:
    li t0, NCOUNT
    bge s0, t0, alldone
    li t0, WINDOW
    slli t1, s0, 5
    add t0, t0, t1
    sd t0, 0(s1)                   /* P.pc */
    li t0, WINDOW + WINSIZE
    sd t0, 16(s1)                  /* P.x2 = sp, top of window */
    mv a0, s1
    li a1, WINDOW
    li a2, WINDOW + WINSIZE
    li a3, 2000000                 /* 1/5 s: plenty for one instruction */
    call down
    la t0, panic                   /* down() leaves mtvec pointed at up(); restore it, the way
                                       kernel.S's own run: loop does right after each down() */
    csrw mtvec, t0
    li t0, RESULTS
    slli t1, s0, 4
    add t0, t0, t1
    ld t1, 384(s1)                 /* mcause */
    sd t1, 0(t0)
    ld t1, 392(s1)                 /* mtval */
    sd t1, 8(t0)
    addi s0, s0, 1
    j loop
alldone:
    li t0, QUIET + 64
    csrr t1, mstatus
    sd t1, 0(t0)
    csrr t1, mtvec
    sd t1, 8(t0)
    csrr t1, mie
    sd t1, 16(t0)
    csrr t1, pmpcfg0
    sd t1, 24(t0)
    csrr t1, pmpcfg2
    sd t1, 32(t0)
    csrr t1, pmpaddr0
    sd t1, 40(t0)
    csrr t1, pmpaddr1
    sd t1, 48(t0)
    li t0, DONE
    li t1, 0x600d
    sw t1, 0(t0)
finish:
1:  j 1b
    .balign 4
    .globl panic
panic:
    li t0, DONE
    li t1, 0xbad
    sw t1, 0(t0)
2:  j 2b
    .data
    .balign 8
P:  .zero 400
    .section .window, "ax"
    .incbin WINDOW_BIN
