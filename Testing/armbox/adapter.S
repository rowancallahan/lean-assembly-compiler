/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* THE ADAPTER for AArch64: all that the rest needs from the processor. Kernel in EL1, program in EL0,
   one processor.
     box_start()          once: page tables on, EL0 switched down to what it needs, timer interrupt routed
     box_new(x0 = i)      memory and registers as for a fresh start of program i; its time limit begins
     box_run() -> x0      runs the program until it comes back: 0 it called, 1 its time is up, 2 it did wrong */
#include "box.h"
#define GICD 0x08000000
#define GICC 0x08010000
#define TIMER_IRQ 27                   /* virtual timer of EL1 */

/* SCTLR_EL1: bits that must be 1 on ARMv8.0 (11 20 22 23 28 29), MMU (0), data cache (2),
   instruction cache (12), stack alignment checks for EL1 (3) and EL0 (4). All other bits are 0. */
#define SCTLR 0x30d0181d
#define MDSCR 0x1000                   /* TDCC: EL0 may not use the debug channel */
#define TCR   0x100803519              /* 39-bit addresses, 4 KiB granule, TTBR0 only, walks cacheable */
#define MAIR  0xff00                   /* 0: device, 1: normal write-back */

    .section .text.start, "ax"
    .globl box_start, box_new, box_run, panic, finish
box_start:
    mrs x0, CurrentEL
    cmp x0, #(1 << 2)
    b.ne panic
    mrs x0, mpidr_el1
    tst x0, #0xff
    b.ne panic                         /* one processor only */
    mrs x0, id_aa64isar0_el1
    tst x0, #(0xf << 60)
    b.ne panic                         /* RNDR: EL0 could read chance, and EL1 cannot stop it */
    mrs x0, id_aa64pfr0_el1
    tst x0, #(0xf << 44)
    b.ne panic                         /* activity monitors: not handled here */
    adr x0, vectors
    msr vbar_el1, x0
    msr cpacr_el1, xzr                 /* no FP, vector, SVE, SME: trapped */
    msr cntkctl_el1, xzr               /* no clocks, no timers, no event stream for EL0 */
    msr pmuserenr_el0, xzr             /* no performance counters for EL0 */
    ldr x0, =MDSCR
    msr mdscr_el1, x0
    ldr x0, =MAIR
    msr mair_el1, x0
    ldr x0, =TCR
    msr tcr_el1, x0
    adr x0, table1
    msr ttbr0_el1, x0
    msr ttbr1_el1, xzr
    dsb sy
    tlbi vmalle1
    ic iallu
    dsb sy
    isb
    ldr x0, =SCTLR
    msr sctlr_el1, x0
    isb
    ldr x0, =GICD
    mov w1, #(1 << TIMER_IRQ)
    str w1, [x0, #0x100]               /* enable the one interrupt */
    mov w1, #1
    str w1, [x0]
    ldr x0, =GICC
    mov w2, #0xff
    str w2, [x0, #4]                   /* priority mask: all */
    str w1, [x0]
    ret

box_new:                               /* x0 = which program */
    ldr x1, =WINDOW
    ldr x2, =WINDOW + WINSIZE
1:  stp xzr, xzr, [x1], #16            /* wipe what the one before left */
    cmp x1, x2
    b.ne 1b
    adrp x3, progs
    add x3, x3, :lo12:progs
    mov x4, #24
    madd x3, x0, x4, x3                /* entry i: */
    ldp x4, x5, [x3]                   /* where, how long */
    ldr x7, [x3, #16]                  /* time limit in ticks of the counter; 0: one second */
    cmp x5, #WINSIZE
    b.hi panic
    ldr x1, =WINDOW
    cbz x5, 3f
2:  ldrb w6, [x4], #1
    strb w6, [x1], #1
    subs x5, x5, #1
    b.ne 2b
3:  ldr x1, =P
    mov x2, #P_OURS
4:  sub x2, x2, #8
    str xzr, [x1, x2]                  /* registers, sp, flags */
    cbnz x2, 4b
    ldr x2, =WINDOW
    str x2, [x1, #P_PC]
    ldr x2, =WINDOW + WINSIZE
    str x2, [x1, #P_SP]
    msr tpidr_el0, xzr                 /* the two thread registers that EL0 can read */
    msr tpidrro_el0, xzr
    mrs x2, cntfrq_el0                 /* for the whole program */
    cmp x7, #0
    csel x2, x2, x7, eq
    msr cntv_tval_el0, x2
    mov x2, #1
    msr cntv_ctl_el0, x2
    isb
    ret

/* The way down. */
box_run:
    ldr x0, =WINDOW                    /* the window may hold new code */
    ldr x1, =WINDOW + WINSIZE
1:  dc cvau, x0
    add x0, x0, #16                    /* the smallest cache line there is */
    cmp x0, x1
    b.ne 1b
    dsb ish
    ic iallu
    dsb ish
    isb
    ldr x0, =P
    stp x19, x20, [x0, #P_OURS]
    stp x21, x22, [x0, #P_OURS + 16]
    stp x23, x24, [x0, #P_OURS + 32]
    stp x25, x26, [x0, #P_OURS + 48]
    stp x27, x28, [x0, #P_OURS + 64]
    stp x29, x30, [x0, #P_OURS + 80]
    mov x1, sp
    str x1, [x0, #P_OURSP]
    mov sp, x0                         /* while EL0 runs, sp of EL1 is P */
    ldr x1, [sp, #P_PC]
    msr elr_el1, x1
    ldr x1, [sp, #P_SP]
    msr sp_el0, x1
    ldr x1, [sp, #P_FLAGS]
    tst x1, #0x1f
    b.ne panic                         /* only back to EL0, AArch64 */
    msr spsr_el1, x1
    ldp x2, x3, [sp, #16]
    ldp x4, x5, [sp, #32]
    ldp x6, x7, [sp, #48]
    ldp x8, x9, [sp, #64]
    ldp x10, x11, [sp, #80]
    ldp x12, x13, [sp, #96]
    ldp x14, x15, [sp, #112]
    ldp x16, x17, [sp, #128]
    ldp x18, x19, [sp, #144]
    ldp x20, x21, [sp, #160]
    ldp x22, x23, [sp, #176]
    ldp x24, x25, [sp, #192]
    ldp x26, x27, [sp, #208]
    ldp x28, x29, [sp, #224]
    ldr x30, [sp, #240]
    ldp x0, x1, [sp]
    eret
    dsb nsh                            /* nothing runs on past an eret */
    isb

/* The way up: from a vector, x0 x1 saved, x0 = 0 synchronous, 1 interrupt. */
up:
    stp x2, x3, [sp, #16]
    stp x4, x5, [sp, #32]
    stp x6, x7, [sp, #48]
    stp x8, x9, [sp, #64]
    stp x10, x11, [sp, #80]
    stp x12, x13, [sp, #96]
    stp x14, x15, [sp, #112]
    stp x16, x17, [sp, #128]
    stp x18, x19, [sp, #144]
    stp x20, x21, [sp, #160]
    stp x22, x23, [sp, #176]
    stp x24, x25, [sp, #192]
    stp x26, x27, [sp, #208]
    stp x28, x29, [sp, #224]
    str x30, [sp, #240]
    mrs x1, elr_el1
    str x1, [sp, #P_PC]
    mrs x1, sp_el0
    str x1, [sp, #P_SP]
    mrs x1, spsr_el1
    str x1, [sp, #P_FLAGS]
    mrs x1, esr_el1
    str x1, [sp, #P_ESR]
    mrs x2, far_el1
    str x2, [sp, #P_FAR]
    cbnz x0, 1f
    lsr x1, x1, #26
    cmp x1, #0x15                      /* svc from AArch64 */
    mov x1, #2
    csel x0, xzr, x1, eq
    b 2f
1:  ldr x1, =GICC
    ldr w2, [x1, #0xc]                 /* which interrupt: only the timer is on */
    cmp w2, #TIMER_IRQ
    b.ne panic
    msr cntv_ctl_el0, xzr
    isb
    str w2, [x1, #0x10]
2:  ldp x19, x20, [sp, #P_OURS]
    ldp x21, x22, [sp, #P_OURS + 16]
    ldp x23, x24, [sp, #P_OURS + 32]
    ldp x25, x26, [sp, #P_OURS + 48]
    ldp x27, x28, [sp, #P_OURS + 64]
    ldp x29, x30, [sp, #P_OURS + 80]
    ldr x1, [sp, #P_OURSP]
    mov sp, x1
    ret

/* The end: leave QEMU with status x0 (semihosting). 99: our code gave up. */
panic:
    mov x0, #99
finish:
    adrp x1, exitblock
    add x1, x1, :lo12:exitblock
    mov x2, #0x26
    movk x2, #2, lsl #16               /* ADP_Stopped_ApplicationExit */
    stp x2, x0, [x1]
    mov w0, #0x18                      /* SYS_EXIT */
    hlt #0xf000
    b .

/* One vector table. 16 entries of 128 bytes. */
.macro never
    .balign 128
    b panic
.endm
.macro from_el0 reason
    .balign 128
    stp x0, x1, [sp]
    mov x0, #\reason
    b up
.endm
    .balign 2048
vectors:
    never; never; never; never         /* from EL1 with SP_EL0 */
    never; never; never; never         /* from EL1 */
    from_el0 0; from_el0 1; never; never   /* from EL0: sync, IRQ, FIQ, SError */
    never; never; never; never         /* from AArch32 */

/* PAGE TABLES, part of the code: fixed, and EL1 cannot write them either.
   Bits: 0 valid, 1 (table or page), 2 normal memory, 6 EL0 may access, 7 read only,
   8-9 shareable, 10 accessed, 53 EL1 may not execute, 54 EL0 may not execute. */
#define XN1 (1 << 53)
#define XN0 (1 << 54)
#define DEVICE 0x401                       /* AF, block */
#define NORMAL 0x705                       /* AF, inner shareable, normal, block */
/* Each table is written out to all of its 512 entries: in a code section the assembler pads with
   nop words, and those read as valid entries. */
    .balign 4096, 0
table1:                                    /* 1 GiB each */
    .quad 0 + DEVICE + XN0 + XN1           /* devices: UART, GIC, virtio */
    .quad 0
    .quad table2 + 3
    .fill 509, 8, 0
table2:                                    /* 2 MiB each, from 0x80000000 */
    .quad 0x80000000 + NORMAL + 0x80 + XN0         /* our code, tables, programs */
    .quad 0x80200000 + NORMAL + XN0 + XN1          /* our data */
    .quad table3 + 3                               /* 0x80400000: the window */
    .fill 5, 8, 0
    .set a, WORK
    .rept 8                                        /* nano's work area */
    .quad a + NORMAL + XN0 + XN1
    .set a, a + 0x200000
    .endr
    .fill 496, 8, 0
table3:                                    /* 4 KiB each */
    .set a, WINDOW
    .rept WINSIZE / 4096
    .quad a + NORMAL + 2 + 0x40 + XN1             /* EL0: read, write, execute */
    .set a, a + 4096
    .endr
    .fill 512 - WINSIZE / 4096, 8, 0
    .if . - table1 != 3 * 4096
    .error "a page table does not have 512 entries"
    .endif
    .ltorg

    .section .bss
    .balign 16
exitblock: .skip 16
