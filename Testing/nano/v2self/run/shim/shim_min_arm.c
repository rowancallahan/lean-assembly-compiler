/* shim_min_arm: freestanding AArch64 Linux shim, no libc.  Usage: shim_min_arm CODE.bin IN OUT [MAX_INPUT bytes, 1048576 if not given]
   Build: aarch64-linux-gnu-gcc -O2 -static -nostdlib -ffreestanding -fno-builtin -fno-stack-protector shim_min_arm.c -o shim_min_arm
   Same contract and exit codes as shim_arm.c (0 ok, 1 code reported -12/-105/-34, 2 setup, 3 write failed). Linux only. UNPROVEN GLUE. */
enum { CODE = 4 << 20, OUT = 1 << 27, WORK = 1 << 30, GUARD = 65536 };

static long sys(long n, long a, long b, long c, long d, long e, long f) {
    register long x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c;
    register long x3 __asm__("x3") = d, x4 __asm__("x4") = e, x5 __asm__("x5") = f, x8 __asm__("x8") = n;
    __asm__ volatile("svc 0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8) : "memory", "cc");
    return x0;
}
/* generic Linux syscall numbers (same on riscv64 and aarch64) */
#define OPENAT(p, fl, m) sys(56, -100, (long)(p), fl, m, 0, 0)
#define CLOSE(fd)        sys(57, fd, 0, 0, 0, 0, 0)
#define READ(fd, b, n)   sys(63, fd, (long)(b), n, 0, 0, 0)
#define WRITE(fd, b, n)  sys(64, fd, (long)(b), n, 0, 0, 0)
#define EXIT(c)          sys(94, c, 0, 0, 0, 0, 0)
#define MMAP(n, prot)    ((unsigned char *)sys(222, 0, n, prot, 0x22 /* PRIVATE|ANONYMOUS */, -1, 0))
#define MPROTECT(p, n, prot) sys(226, (long)(p), n, prot, 0, 0, 0)

__attribute__((noreturn)) static void die(long code) { EXIT(code); for (;;) {} }
static unsigned char *map(long n, long prot) {               /* mmap returns -errno on failure */
    unsigned char *p = MMAP(n, prot);
    if ((unsigned long)p > -4096UL) die(2);
    return p;
}
static long slurp(const char *path, unsigned char *buf, long max) {   /* reads up to max+1 bytes; > max = too long */
    long fd = OPENAT(path, 0, 0), n = 0, r = 0;
    if (fd < 0) die(2);
    while (n <= max && (r = READ(fd, buf + n, max + 1 - n)) > 0) n += r;
    if (r < 0) die(2);
    CLOSE(fd);
    if (n > max) die(2);
    return n;
}

__attribute__((noreturn, used)) void cmain(long *sp) {
    if (sp[0] != 4 && sp[0] != 5) die(2);
    char **argv = (char **)(sp + 1);
    long IN = 1 << 20;                                       /* the longest input of this run, chosen by the caller */
    if (sp[0] == 5) { IN = 0; for (char *c = argv[4]; *c; c++) { if (*c < '0' || *c > '9' || IN > 1L << 40) die(2); IN = IN * 10 + (*c - '0'); } }
    unsigned char *code = map(CODE + 1, 7), *in = map(IN + 1, 3), *out = map(OUT + GUARD, 3), *work = map(WORK, 3);
    if (MPROTECT(out + OUT, GUARD, 0)) die(2);              /* an output overrun faults */
    slurp(argv[1], code, CODE);
    long in_len = slurp(argv[2], in, IN);
    unsigned long ctr, dl, il;                                 /* make the code visible to instruction fetch */
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    dl = 4UL << ((ctr >> 16) & 15); il = 4UL << (ctr & 15);
    for (unsigned long p = (unsigned long)code & -dl; p < (unsigned long)code + CODE; p += dl) __asm__ volatile("dc cvau, %0" :: "r"(p) : "memory");
    __asm__ volatile("dsb ish" ::: "memory");
    for (unsigned long p = (unsigned long)code & -il; p < (unsigned long)code + CODE; p += il) __asm__ volatile("ic ivau, %0" :: "r"(p) : "memory");
    __asm__ volatile("dsb ish\n isb" ::: "memory");

    /* x0 input, x1 length, x2 work base, x3 output, x14 its length, x4 = sp = work top, x30 return; contract keeps x19..x29, sp */
    register long x0 __asm__("x0") = (long)in, x1 __asm__("x1") = in_len;
    register long x2 __asm__("x2") = (long)work, x3 __asm__("x3") = (long)out, x14 __asm__("x14") = OUT;
    register long x4 __asm__("x4") = (long)work + WORK;
    __asm__ volatile("mov x19, sp\n mov sp, %[top]\n blr %[code]\n mov sp, x19"
        : "+r"(x0), "+r"(x1), "+r"(x2), "+r"(x3), "+r"(x4), "+r"(x14) : [top] "r"(x4), [code] "r"(code)
        : "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x15", "x16", "x17", "x18", "x19", "x30",
          "cc", "memory");

    long status = x0, len = x1;              /* copy out: explicit register variables are only valid in the asm */
    if (status != 0 || len < 0 || len > OUT) die(1);
    long fd = OPENAT(argv[3], 01 | 0100 | 01000 /* WRONLY|CREAT|TRUNC */, 0644), n = 0, r = 0;
    if (fd < 0) die(3);
    while (n < len && (r = WRITE(fd, out + n, len - n)) > 0) n += r;
    if (n != len || CLOSE(fd)) die(3);
    die(0);
    for (;;) {}
}

/* entry: the kernel leaves argc, argv[] at sp */
__asm__(".global _start\n_start:\n mov x0, sp\n bl cmain\n");
