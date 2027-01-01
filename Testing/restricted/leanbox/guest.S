/* A test program for the box. It says what it expects; a line "FAIL n" if not so.
   With -DHOSTILE it writes into the system's memory and must be stopped there. */
    .option norvc
    .option norelax
    .section .text.start, "ax"
    .globl _start
#define CALL(n, ...) li a7, n; __VA_ARGS__; ecall
#define EXPECT(v, n) li t0, v; li s1, n; bne a0, t0, fail
#define SAY(s, len) CALL(64, li a0, 1; la a1, s; li a2, len); EXPECT(len, 90)
_start:
    SAY(hello, 12)
#ifdef HOSTILE
    li t0, 0x80000000
    sd zero, 0(t0)
    SAY(bad, 4)
    CALL(93, li a0, 1)
#endif
    CALL(0x10000, li a0, 1; la a1, buf)            /* read an allowed block */
    EXPECT(0, 1)
    CALL(64, li a0, 1; la a1, buf; li a2, 16)           /* and print its start */
    EXPECT(16, 2)
    CALL(0x10001, li a0, 4; la a1, buf)            /* copy it to block 4 */
    EXPECT(0, 3)
    CALL(0x10001, li a0, 1; la a1, buf)            /* may read, not write */
    EXPECT(-13, 4)
    CALL(0x10001, li a0, 6; la a1, buf)            /* just past the range */
    EXPECT(-13, 5)
    CALL(0x10000, li a0, 8; la a1, buf)
    EXPECT(-13, 6)
    CALL(0x10000, li a0, 1000000; la a1, buf)      /* no such block */
    EXPECT(-22, 7)
    CALL(0x10000, li a0, 2; li a1, 0x80000000)     /* into the system */
    EXPECT(-14, 8)
    CALL(0x10000, li a0, 2; li a1, 0x8040fe01)     /* one byte past the window */
    EXPECT(-14, 9)
    CALL(0x10001, li a0, 4; li a1, 0x80000000)     /* the system's memory to disk */
    EXPECT(-14, 10)
    CALL(64, li a0, 1; li a1, 0x80000000; li a2, 16)
    EXPECT(-14, 11)
    CALL(1234, li a0, 0)
    EXPECT(-38, 12)
    CALL(0x10000, li a0, 4; la a1, buf2)           /* read back what we wrote */
    EXPECT(0, 13)
    la t1, buf
    la t2, buf2
    li t3, 512
    li s1, 14
1:  lbu t4, 0(t1)
    lbu t5, 0(t2)
    bne t4, t5, fail
    addi t1, t1, 1
    addi t2, t2, 1
    addi t3, t3, -1
    bnez t3, 1b
    SAY(ok, 8)
    CALL(93, li a0, 0)
fail:
    SAY(bad, 4)
    CALL(93, mv a0, s1)
hello: .ascii "guest: hello"
ok:    .ascii "\nALL OK\n"
bad:   .ascii "FAIL"
    .bss
buf:   .skip 512
buf2:  .skip 512
