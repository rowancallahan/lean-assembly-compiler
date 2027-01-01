/* shim_rv: run nano-compiled RISC-V code natively.  Usage: ./shim_rv CODE.bin [MAX_INPUT] < input > output
   Build: riscv64-linux-gnu-gcc -O2 -static shim_rv.c -o shim_rv.   UNPROVEN GLUE, no bounds checks. */
#include <stdio.h>
#include <stdlib.h>
#include "../accepted.h"
#include <sys/mman.h>
enum { CODE = 4 << 20, OUT = 1 << 27, WORK = 1 << 30 };          /* fixed sizes, bytes */
static long work[WORK / 8];                                                      /* 8-aligned, zero */

int main(int argc, char **argv) {
    FILE *f = argc == 2 || argc == 3 ? fopen(argv[1], "rb") : 0;
    if (!f) return fprintf(stderr, "usage: shim_rv CODE.bin [MAX_INPUT bytes, 1048576 if not given] < input > output\n"), 2;
    long IN = argc == 3 ? atol(argv[2]) : 1 << 20;                                 /* the longest input of this run, chosen by the caller */
    unsigned char *in = IN < 1 ? MAP_FAILED : mmap(0, IN + 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);   /* +1: detect too long */
    if (in == MAP_FAILED) return fprintf(stderr, "shim_rv: no block for an input of %ld bytes\n", IN), 2;
    unsigned char *code = mmap(0, CODE + 1, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) return fprintf(stderr, "shim_rv: no executable memory\n"), 2;
    long code_len = fread(code, 1, CODE + 1, f), in_len = fread(in, 1, IN + 1, stdin);   /* limits: <= CODE, <= IN */
    if (code_len > CODE || in_len > IN) return fprintf(stderr, "shim_rv: code > 4 MiB or input > %ld bytes (the second argument allows more)\n", IN), 2;
    __builtin___clear_cache((char *)code, (char *)code + code_len);
    /* the code stops with status -34 if its output is longer than OUT. An inaccessible page right after the output block checks it:
       an overrun would fault here (OUT is a multiple of the page size) */
    unsigned char *out = mmap(0, OUT + 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (out == MAP_FAILED || mprotect(out + OUT, 65536, PROT_NONE)) return fprintf(stderr, "shim_rv: no output block\n"), 2;

    /* the code's convention: a0 input, a1 its length, a2 work base, a3 output, a4 its length, sp = work top, ra = return */
    register long a0 __asm__("a0") = (long)in, a1 __asm__("a1") = in_len;
    register long a2 __asm__("a2") = (long)work, a3 __asm__("a3") = (long)out, a4 __asm__("a4") = OUT;
    long top = (long)work + WORK;
    /* park our sp in s1 (the code keeps sp and s0..s11), use the work block as stack, call, switch back */
    __asm__ volatile("mv s1, sp\n mv sp, %[top]\n jalr ra, %[code], 0\n mv sp, s1"
        : "+r"(a0), "+r"(a1), "+r"(a2), "+r"(a3), "+r"(a4) : [top] "r"(top), [code] "r"(code)
        : "ra", "s1", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "a5", "a6", "a7", "memory");

    /* a0: 0 ok, -12 out of work memory, -105 buffer capacity, -34 output longer than OUT; a1: output length */
    long status = a0, len = a1;   /* copy out at once: explicit register variables are only defined as asm operands */
    if (refused(code_len, status, len)) return 4;
    fprintf(stderr, "shim_rv: status %ld, %ld output bytes\n", status, len);
    if (status != 0 || len < 0 || len > OUT) return 1;
    accepted(code_len, in, in_len, len);
    if (fwrite(out, 1, len, stdout) != (size_t)len || fclose(stdout)) return fprintf(stderr, "shim_rv: write failed\n"), 3;
    return 0;
}
