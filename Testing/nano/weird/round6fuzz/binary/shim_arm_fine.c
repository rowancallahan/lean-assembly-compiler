/* shim_arm: the same for AArch64 (macOS, Linux), for code from Testing/nano/v2self/arm/rv2arm (tested under qemu-aarch64).
   Usage: ./shim_arm CODE.bin < input > output.   Build: cc -O2 shim_arm.c -o shim_arm.   UNPROVEN GLUE. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "accepted.h"
#include <sys/mman.h>
#ifdef __APPLE__                             /* macOS: executable memory must be MAP_JIT, written with protection off */
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#else                                        /* Linux: nothing special */
enum { MAP_JIT = 0 };
static void pthread_jit_write_protect_np(int on) { (void)on; }
static void sys_icache_invalidate(void *p, long n) { __builtin___clear_cache((char *)p, (char *)p + n); }
#endif
#ifdef __APPLE__
#define X18
#else
#define X18 "x18",
#endif
enum { CODE = 4 << 20, IN = 1 << 20, OUT = 1 << 27, WORK = 1 << 30 };
static unsigned char in[IN + 1];                                                /* +1: detect too long */
static long *work;                                                              /* PATCHED: variable-size (was static array) */

int main(int argc, char **argv) {
    /* PATCHED for fine-grained byte-level work-budget sweeps (WEIRD round six, binary layer): optional 2nd CLI
     * arg = work size in bytes (default WORK = 1<<30, the stock fixed size). Not part of any proof. */
    long work_bytes = (argc >= 3) ? strtol(argv[2], 0, 10) : WORK;
    if (work_bytes < 16) work_bytes = 16;
    work = aligned_alloc(16, (work_bytes + 15) & ~15L);
    if (!work) return fprintf(stderr, "shim_arm: out of host memory for the work block\n"), 2;
    memset(work, 0, work_bytes);
    FILE *f = argc >= 2 ? fopen(argv[1], "rb") : 0;
    if (!f) return fprintf(stderr, "usage: shim_arm CODE.bin [work_bytes] < input > output\n"), 2;
    unsigned char *code = mmap(0, CODE + 1, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (code == MAP_FAILED) return fprintf(stderr, "shim_arm: the host refuses writable+executable memory\n"), 2;
    pthread_jit_write_protect_np(0);
    long code_len = fread(code, 1, CODE + 1, f), in_len = fread(in, 1, IN + 1, stdin);   /* limits: <= CODE, <= IN */
    if (code_len > CODE || in_len > IN) return fprintf(stderr, "shim_arm: code > 4 MiB or input > 2^20 bytes\n"), 2;
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(code, code_len);
    /* inaccessible page after the output block: an overrun faults instead of overwriting other memory */
    unsigned char *out = mmap(0, OUT + 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (out == MAP_FAILED || mprotect(out + OUT, 65536, PROT_NONE)) return fprintf(stderr, "shim_arm: no output block\n"), 2;

    /* x0 input, x1 its length, x2 work base, x3 output, x14 its length, x4 = sp = work top, x30 = return; our sp waits in x19.
       (rv2arm code reads the work top from x4 and never uses sp; sp is still set, for code that reads it.)
       The proved contract keeps only x19..x29 and sp (armMapping.kept), so x0..x18, x30 and the flags (NZCV, set by `subs`)
       are clobbered. x18 is listed on Linux; macOS reserves it and forbids listing it, and the generators never write it
       (by construction, not by proof). */
    register long x0 __asm__("x0") = (long)in, x1 __asm__("x1") = in_len;
    register long x2 __asm__("x2") = (long)work, x3 __asm__("x3") = (long)out, x14 __asm__("x14") = OUT;
    register long x4 __asm__("x4") = (long)work + work_bytes;
    __asm__ volatile("mov x19, sp\n mov sp, %[top]\n blr %[code]\n mov sp, x19"
        : "+r"(x0), "+r"(x1), "+r"(x2), "+r"(x3), "+r"(x4), "+r"(x14) : [top] "r"(x4), [code] "r"(code)
        : "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x15", "x16", "x17", X18 "x19", "x30", "cc", "memory");

    long status = x0, len = x1;   /* copy out at once: explicit register variables are only defined as asm operands */
    if (refused(code_len, status, len)) return 4;
    fprintf(stderr, "shim_arm: status %ld, %ld output bytes\n", status, len);
    if (status != 0 || len < 0 || len > OUT) return 1;
    accepted(code_len, in, in_len, len);
    if (fwrite(out, 1, len, stdout) != (size_t)len || fclose(stdout)) return fprintf(stderr, "shim_arm: write failed\n"), 3;
    return 0;
}
