// SPDX-License-Identifier: GPL-2.0-only
// Not a port: start-up and trap entry of the QEMU machine "virt", without firmware. Unproved.
// `regs` holds the running thread's registers in the order of `Register` in RegisterSet.lean:
// LR SP GP S0-S11 A0-A7 T0-T6 TP SCAUSE SSTATUS FaultIP NextIP. mscratch points to it while a thread runs.
.macro each op
  \op ra, 0*8(t6)
  \op sp, 1*8(t6)
  \op gp, 2*8(t6)
  .irp n, 0,1,2,3,4,5,6,7,8,9,10,11
  \op s\n, (3+\n)*8(t6)
  .endr
  .irp n, 0,1,2,3,4,5,6,7
  \op a\n, (15+\n)*8(t6)
  .endr
  .irp n, 0,1,2,3,4,5
  \op t\n, (23+\n)*8(t6)
  .endr
  \op tp, 30*8(t6)
.endm

.section .text.start
.globl _start
_start:
  csrr t0, mhartid
  bnez t0, park
  la sp, stack_end
  la t0, bss_start
  la t1, bss_end
1: sd zero, 0(t0)
  addi t0, t0, 8
  bltu t0, t1, 1b
  la t0, dead          // a trap of the kernel itself
  csrw mtvec, t0
  li t0, (0x80400000 >> 2) | 0x1fff   // user mode: 64 KiB of programs, nothing else
  csrw pmpaddr0, t0
  li t0, 0x1f          // NAPOT, read, write, execute
  csrw pmpcfg0, t0
  call kmain           // chooses the first thread
.globl to_user
to_user:
  la t6, regs
  csrw mscratch, t6
  ld t0, 34*8(t6)      // NextIP
  csrw mepc, t0
  li t0, 0x1800        // MPP = user mode
  csrc mstatus, t0
  la t0, trap
  csrw mtvec, t0
  each ld
  ld t6, 29*8(t6)
  mret

.balign 4
trap:
  csrrw t6, mscratch, t6
  each sd
  csrr t0, mscratch
  sd t0, 29*8(t6)      // T6
  csrr t0, mepc
  sd t0, 33*8(t6)      // FaultIP
  sd t0, 34*8(t6)
  la t0, dead
  csrw mtvec, t0
  la sp, stack_end
  csrr a0, mcause
  call ktrap
  j to_user

.balign 4
dead:
  la sp, stack_end
  csrr a0, mcause
  csrr a1, mepc
  csrr a2, mtval
  call kdead
park:
  wfi
  j park
