/* TRUSTED: serial line (16550) and disk (virtio-blk over MMIO, one queue, polling). */
#define UART 0x10000000
#define VIO 0x10001000
    .option norvc
    .option norelax
    .text
    .globl putn, puts, puthex, blk_init, blk_io
putn:                              /* a0 = bytes, a1 = how many */
    li t0, UART
1:  beqz a1, 3f
2:  lbu t1, 5(t0)
    andi t1, t1, 0x20
    beqz t1, 2b
    lbu t1, 0(a0)
    sb t1, 0(t0)
    addi a0, a0, 1
    addi a1, a1, -1
    j 1b
3:  ret
puts:                              /* a0 = text ending in 0 */
    mv a1, a0
1:  lbu t0, 0(a1)
    beqz t0, 2f
    addi a1, a1, 1
    j 1b
2:  sub a1, a1, a0
    j putn
puthex:                            /* a0 as 16 digits and a newline */
    la t2, hexbuf
    li t3, 60
    mv t4, t2
1:  srl t5, a0, t3
    andi t5, t5, 15
    li t6, 10
    addi t5, t5, '0'
    li t6, '9'
    ble t5, t6, 2f
    addi t5, t5, 'a' - '0' - 10
2:  sb t5, 0(t4)
    addi t4, t4, 1
    addi t3, t3, -4
    bgez t3, 1b
    li t5, 10
    sb t5, 0(t4)
    mv a0, t2
    li a1, 17
    j putn

/* every surprise from the device is a panic */
#define MUST(off, value) lw t1, off(t0); li t2, value; bne t1, t2, panic
blk_init:                          /* leaves s11 = number of blocks */
    li t0, VIO
    MUST(0x000, 0x74726976)        /* "virt" */
    MUST(0x004, 2)                 /* modern */
    MUST(0x008, 2)                 /* a disk */
    sw zero, 0x70(t0)              /* reset */
    li t1, 3
    sw t1, 0x70(t0)                /* acknowledge, driver */
    li t1, 1
    sw t1, 0x24(t0)
    sw t1, 0x20(t0)                /* VERSION_1, nothing else */
    sw zero, 0x24(t0)
    sw zero, 0x20(t0)
    li t1, 11
    sw t1, 0x70(t0)                /* features ok */
    MUST(0x70, 11)
    sw zero, 0x30(t0)              /* queue 0 */
    lw t1, 0x34(t0)
    li t2, 4
    bltu t1, t2, panic
    sw t2, 0x38(t0)
    la t1, desc
    sw t1, 0x80(t0)                /* addresses are below 4 GiB ... */
    sw zero, 0x84(t0)              /* ... as signed values of lui: high word 0 */
    la t1, avail
    sw t1, 0x90(t0)
    sw zero, 0x94(t0)
    la t1, used
    sw t1, 0xa0(t0)
    sw zero, 0xa4(t0)
    li t1, 1
    sw t1, 0x44(t0)                /* queue ready */
    li t1, 15
    sw t1, 0x70(t0)                /* driver ok */
    lwu t1, 0x100(t0)
    lwu t2, 0x104(t0)
    slli t2, t2, 32
    or s11, t1, t2
    ret

blk_io:                            /* a0 = 0 read, 1 write; a1 = block. Data in blockbuf. a0 = 0 ok */
    la t0, header
    sw a0, 0(t0)
    sw zero, 4(t0)
    sd a1, 8(t0)
    la t1, status
    li t2, 0xff
    sb t2, 0(t1)
    la t1, desc
    sd t0, 0(t1)                   /* 0: header, then 1 */
    li t2, 16
    sw t2, 8(t1)
    li t2, 1
    sh t2, 12(t1)
    sh t2, 14(t1)
    la t2, blockbuf
    sd t2, 16(t1)                  /* 1: data, then 2; the device writes it on a read */
    li t2, 512
    sw t2, 24(t1)
    li t2, 3
    beqz a0, 1f
    li t2, 1
1:  sh t2, 28(t1)
    li t2, 2
    sh t2, 30(t1)
    la t2, status
    sd t2, 32(t1)                  /* 2: status, the device writes it */
    li t2, 1
    sw t2, 40(t1)
    li t2, 2
    sh t2, 44(t1)
    sh zero, 46(t1)
    la t1, avail
    lhu t2, 2(t1)                  /* how many we have given */
    andi t3, t2, 3
    slli t3, t3, 1
    add t3, t1, t3
    sh zero, 4(t3)                 /* the chain starts at 0 */
    addi t2, t2, 1
    slli t2, t2, 48
    srli t2, t2, 48
    fence iorw, iorw
    sh t2, 2(t1)
    fence iorw, iorw
    li t0, VIO
    sw zero, 0x50(t0)              /* notify */
    la t1, used
    li t4, 100000000
2:  lhu t3, 2(t1)
    beq t3, t2, 3f
    addi t4, t4, -1
    bnez t4, 2b
    j panic                        /* the disk does not answer */
3:  fence iorw, iorw
    la t1, status
    lbu a0, 0(t1)
    ret
    .section .bss
    .balign 16
desc:   .skip 64
avail:  .skip 12
    .balign 4
used:   .skip 40
header: .skip 16
status: .skip 1
hexbuf: .skip 17
