/* shim_min_rv: freestanding RISC-V Linux shim, no libc.  Usage: shim_min_rv CODE.bin IN OUT [MAX_INPUT bytes, 1048576 if not given]
   Build: riscv64-linux-gnu-gcc -O2 -static -nostdlib -ffreestanding -fno-builtin -fno-stack-protector shim_min_rv.c -o shim_min_rv
   Same contract and exit codes as shim_rv.c (0 ok, 1 code reported -12/-105/-34, 2 setup, 3 write failed). UNPROVEN GLUE. */
enum { CODE = 4 << 20, OUT = 1 << 27, WORK = 1 << 30, GUARD = 65536 };

static long sys(long n, long a, long b, long c, long d, long e, long f) {
    register long a0 __asm__("a0") = a, a1 __asm__("a1") = b, a2 __asm__("a2") = c;
    register long a3 __asm__("a3") = d, a4 __asm__("a4") = e, a5 __asm__("a5") = f, a7 __asm__("a7") = n;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a3), "r"(a4), "r"(a5), "r"(a7) : "memory");
    return a0;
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
    __asm__ volatile("fence.i" ::: "memory");

    register long a0 __asm__("a0") = (long)in, a1 __asm__("a1") = in_len;
    register long a2 __asm__("a2") = (long)work, a3 __asm__("a3") = (long)out, a4 __asm__("a4") = OUT;
    long top = (long)work + WORK;
    __asm__ volatile("mv s1, sp\n mv sp, %[top]\n jalr ra, %[code], 0\n mv sp, s1"
        : "+r"(a0), "+r"(a1), "+r"(a2), "+r"(a3), "+r"(a4) : [top] "r"(top), [code] "r"(code)
        : "ra", "s1", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "a5", "a6", "a7", "memory");

    long status = a0, len = a1;              /* copy out: explicit register variables are only valid in the asm */
    if (status != 0 || len < 0 || len > OUT) die(1);
    long fd = OPENAT(argv[3], 01 | 0100 | 01000 /* WRONLY|CREAT|TRUNC */, 0644), n = 0, r = 0;
    if (fd < 0) die(3);
    while (n < len && (r = WRITE(fd, out + n, len - n)) > 0) n += r;
    if (n != len || CLOSE(fd)) die(3);
    die(0);
    for (;;) {}
}

/* entry: the kernel leaves argc, argv[] at sp; gp must be set for the linker's gp-relative addressing */
__asm__(".global _start\n_start:\n .option push\n .option norelax\n la gp, __global_pointer$\n .option pop\n"
        " mv a0, sp\n call cmain\n");
