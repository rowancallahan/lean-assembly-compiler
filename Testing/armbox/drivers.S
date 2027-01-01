/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* TRUSTED: serial line (PL011) and disk (virtio-blk over MMIO, one queue, polling). The same
   steps as ../restricted/leanbox/drivers.S. They use x0..x8 only. */
#define UART 0x09000000
#define VIO  0x0a000000
    .text
    .globl putn, blk_init, blk_io
putn:                                  /* x0 = bytes, x1 = how many */
    ldr x2, =UART
1:  cbz x1, 3f
2:  ldr w3, [x2, #0x18]
    tbnz w3, #5, 2b                    /* send buffer full */
    ldrb w3, [x0], #1
    str w3, [x2]
    sub x1, x1, #1
    b 1b
3:  ret
/* every surprise from the device is a panic */
.macro must off, value
    ldr w1, [x0, #\off]
    ldr w2, =\value
    cmp w1, w2
    b.ne panic
.endm
blk_init:                              /* returns x0 = number of blocks */
    ldr x0, =VIO
    must 0x000, 0x74726976             /* "virt" */
    must 0x004, 2                      /* modern */
    must 0x008, 2                      /* a disk */
    str wzr, [x0, #0x70]               /* reset */
    mov w1, #3
    str w1, [x0, #0x70]                /* acknowledge, driver */
    mov w1, #1
    str w1, [x0, #0x24]
    str w1, [x0, #0x20]                /* VERSION_1, nothing else */
    str wzr, [x0, #0x24]
    str wzr, [x0, #0x20]
    mov w1, #11
    str w1, [x0, #0x70]                /* features ok */
    must 0x70, 11
    str wzr, [x0, #0x30]               /* queue 0 */
    ldr w1, [x0, #0x34]
    cmp w1, #4
    b.lo panic
    mov w1, #4
    str w1, [x0, #0x38]
    ldr x1, =desc
    str w1, [x0, #0x80]                /* addresses are below 4 GiB */
    str wzr, [x0, #0x84]
    ldr x1, =avail
    str w1, [x0, #0x90]
    str wzr, [x0, #0x94]
    ldr x1, =used
    str w1, [x0, #0xa0]
    str wzr, [x0, #0xa4]
    mov w1, #1
    str w1, [x0, #0x44]                /* queue ready */
    mov w1, #15
    str w1, [x0, #0x70]                /* driver ok */
    ldr w1, [x0, #0x100]
    ldr w2, [x0, #0x104]
    orr x0, x1, x2, lsl #32
    ret

blk_io:                                /* x0 = 0 read, 1 write; x1 = block. Data in blockbuf. x0 = 0 ok */
    ldr x2, =header
    stp w0, wzr, [x2]
    str x1, [x2, #8]
    ldr x3, =status
    mov w4, #0xff
    strb w4, [x3]
    ldr x4, =desc
    str x2, [x4]                       /* 0: header, then 1 */
    mov w5, #16
    str w5, [x4, #8]
    mov w5, #1
    strh w5, [x4, #12]
    strh w5, [x4, #14]
    ldr x5, =blockbuf
    str x5, [x4, #16]                  /* 1: data, then 2; the device writes it on a read */
    mov w5, #512
    str w5, [x4, #24]
    mov w5, #3
    cbz w0, 1f
    mov w5, #1
1:  strh w5, [x4, #28]
    mov w5, #2
    strh w5, [x4, #30]
    str x3, [x4, #32]                  /* 2: status, the device writes it */
    mov w5, #1
    str w5, [x4, #40]
    mov w5, #2
    strh w5, [x4, #44]
    strh wzr, [x4, #46]
    ldr x4, =avail
    ldrh w5, [x4, #2]                  /* how many we have given */
    and x6, x5, #3
    add x6, x4, x6, lsl #1
    strh wzr, [x6, #4]                 /* the chain starts at 0 */
    add w5, w5, #1
    and w5, w5, #0xffff
    dsb sy
    strh w5, [x4, #2]
    dsb sy
    ldr x0, =VIO
    str wzr, [x0, #0x50]               /* notify */
    ldr x4, =used
    ldr x6, =100000000
2:  ldrh w7, [x4, #2]
    cmp w7, w5
    b.eq 3f
    subs x6, x6, #1
    b.ne 2b
    b panic                            /* the disk does not answer */
3:  dsb sy
    ldrb w0, [x3]
    ret
    .ltorg
    .section .bss
    .balign 16
desc:   .skip 64
avail:  .skip 12
    .balign 4
used:   .skip 40
header: .skip 16
status: .skip 1
