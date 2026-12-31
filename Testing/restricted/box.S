/* The way from Machine mode into the box and back. RV64, no compressed instructions.
   down(a0 = P, a1 = lo, a2 = hi, a3 = time slice). P, 400 bytes, 8-aligned:
     0 program pc    8*i program xi (i = 1..31)    256..376 our ra sp gp tp s0..s11
     384 mcause      392 mtval */
    .option norvc
    .option norelax
    .text
    .globl down
down:
    csrrci zero, mstatus, 8     /* no interrupt between our instructions */
    sd ra, 256(a0)
    sd sp, 264(a0)
    sd gp, 272(a0)
    sd tp, 280(a0)
    sd s0, 288(a0)
    sd s1, 296(a0)
    sd s2, 304(a0)
    sd s3, 312(a0)
    sd s4, 320(a0)
    sd s5, 328(a0)
    sd s6, 336(a0)
    sd s7, 344(a0)
    sd s8, 352(a0)
    sd s9, 360(a0)
    sd s10, 368(a0)
    sd s11, 376(a0)
    csrw mscratch, a0           /* where P is, for the way up */
at: auipc t0, %pcrel_hi(up)
    addi t0, t0, %pcrel_lo(at)
    csrw mtvec, t0              /* every trap comes to up */
    csrw medeleg, zero
    csrw mideleg, zero
    csrw pmpcfg0, zero          /* nothing left over grants */
    csrw pmpcfg2, zero
    srli a1, a1, 2
    srli a2, a2, 2
    csrw pmpaddr0, a1
    csrw pmpaddr1, a2
    lui t0, 1
    addi t0, t0, -256           /* 0x0F00: entry 1 is TOR, RWX */
    csrw pmpcfg0, t0
    sfence.vma
    csrw senvcfg, zero          /* no User shadow stack */
    csrw satp, zero
    csrw mstatus, zero          /* MPP = User, MPRV = 0, FS = VS = 0 */
    csrw mcounteren, zero       /* no clocks for the program */
    addi t0, zero, 128
    csrw mie, t0                /* the machine timer only */
    lui t0, 0x200c
    ld t1, -8(t0)               /* mtime */
    add t1, t1, a3
    lui t0, 0x2004
    sd t1, 0(t0)                /* mtimecmp */
    ld t0, 0(a0)
    csrw mepc, t0
    ld x1, 8(a0)
    ld x2, 16(a0)
    ld x3, 24(a0)
    ld x4, 32(a0)
    ld x5, 40(a0)
    ld x6, 48(a0)
    ld x7, 56(a0)
    ld x8, 64(a0)
    ld x9, 72(a0)
    ld x11, 88(a0)
    ld x12, 96(a0)
    ld x13, 104(a0)
    ld x14, 112(a0)
    ld x15, 120(a0)
    ld x16, 128(a0)
    ld x17, 136(a0)
    ld x18, 144(a0)
    ld x19, 152(a0)
    ld x20, 160(a0)
    ld x21, 168(a0)
    ld x22, 176(a0)
    ld x23, 184(a0)
    ld x24, 192(a0)
    ld x25, 200(a0)
    ld x26, 208(a0)
    ld x27, 216(a0)
    ld x28, 224(a0)
    ld x29, 232(a0)
    ld x30, 240(a0)
    ld x31, 248(a0)
    ld x10, 80(a0)
    mret

    .balign 4
up: csrrw t6, mscratch, t6      /* t6 = P, its value kept */
    sd x1, 8(t6)
    sd x2, 16(t6)
    sd x3, 24(t6)
    sd x4, 32(t6)
    sd x5, 40(t6)
    sd x6, 48(t6)
    sd x7, 56(t6)
    sd x8, 64(t6)
    sd x9, 72(t6)
    sd x10, 80(t6)
    sd x11, 88(t6)
    sd x12, 96(t6)
    sd x13, 104(t6)
    sd x14, 112(t6)
    sd x15, 120(t6)
    sd x16, 128(t6)
    sd x17, 136(t6)
    sd x18, 144(t6)
    sd x19, 152(t6)
    sd x20, 160(t6)
    sd x21, 168(t6)
    sd x22, 176(t6)
    sd x23, 184(t6)
    sd x24, 192(t6)
    sd x25, 200(t6)
    sd x26, 208(t6)
    sd x27, 216(t6)
    sd x28, 224(t6)
    sd x29, 232(t6)
    sd x30, 240(t6)
    csrr t0, mscratch
    sd t0, 248(t6)              /* the program's x31 */
    csrr t0, mepc
    sd t0, 0(t6)
    csrr t0, mcause
    sd t0, 384(t6)
    csrr t0, mtval
    sd t0, 392(t6)
    ld ra, 256(t6)
    ld sp, 264(t6)
    ld gp, 272(t6)
    ld tp, 280(t6)
    ld s0, 288(t6)
    ld s1, 296(t6)
    ld s2, 304(t6)
    ld s3, 312(t6)
    ld s4, 320(t6)
    ld s5, 328(t6)
    ld s6, 336(t6)
    ld s7, 344(t6)
    ld s8, 352(t6)
    ld s9, 360(t6)
    ld s10, 368(t6)
    ld s11, 376(t6)
    ld a0, 384(t6)              /* why the program stopped */
    csrw pmpcfg0, zero          /* close the box again */
    ret
