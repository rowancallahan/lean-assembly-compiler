/* shim_x86: run nano's flat x86-64 code natively (Linux x86-64). Usage: ./shim_x86 CODE.bin [MAX_INPUT] < input > output.
   Build: cc -O2 shim_x86.c -o shim_x86.   UNPROVEN GLUE (as shim_arm.c).
   Register contract = x86Mapping (Testing/x86/Spec/X86/Kraken.lean, PROPOSED Spec file): rdi input, rsi its length,
   rdx work base, rsp = work top, r8 output, r9 its length, r15 return address; on return rdi = status, rsi = output length.
   Kept (preserved by the code): rbx, rsp (x86Mapping.kept; the trampoline saves the other SysV callee-saved registers). Every block lies in [2^31, 3*2^30), the RAM window of
   x86K (C_correct_g needs 2^31 <= ramStart and ramEnd <= 2^32): code 0x80000000 (15 MiB), input 0x81000000,
   output from the next multiple of 16 MiB on (108 MiB; 0x82000000 for an input of up to 16 MiB), work 128 MiB behind it, up to 0xC0000000. The code is entered by `jmp`, not `call`: nothing is pushed. Signals would be delivered on the work
   stack (rsp); none are installed. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include "../accepted.h"
#include <sys/mman.h>
enum { CODE = 15 << 20, OUT = 108 << 20 };           /* OUT: an eighth of WORK, the most a program can put out */

static void *at(unsigned long addr, unsigned long len, int prot) {
    void *p = mmap((void *)addr, len, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    return p == (void *)addr ? p : 0;
}

int main(int argc, char **argv) {
    FILE *f = argc == 2 || argc == 3 ? fopen(argv[1], "rb") : 0;
    if (!f) return fprintf(stderr, "usage: shim_x86 CODE.bin [MAX_INPUT bytes, 1048576 if not given] < input > output\n"), 2;
    long IN = argc == 3 ? atol(argv[2]) : 1 << 20;                                 /* the longest input of this run, chosen by the caller */
    if (IN < 1 || IN > 256 << 20) return fprintf(stderr, "shim_x86: an input of %ld bytes does not fit beside the output and the work memory\n", IN), 2;
    unsigned long outA = (0x81000000UL + IN + 4096 + 0xFFFFFF) & ~0xFFFFFFUL, workA = outA + 0x8000000, WORK = 0xC0000000UL - workA;   /* 864 MiB for an input of up to 16 MiB */
    unsigned char *code = at(0x80000000UL, CODE + 4096, PROT_READ | PROT_WRITE | PROT_EXEC);
    unsigned char *in = at(0x81000000UL, IN + 4096, PROT_READ | PROT_WRITE);
    unsigned char *out = at(outA, OUT + 65536, PROT_READ | PROT_WRITE);
    unsigned char *work = at(workA, WORK, PROT_READ | PROT_WRITE);
    if (!code || !in || !out || !work) return fprintf(stderr, "shim_x86: cannot map the blocks\n"), 2;
    long code_len = fread(code, 1, CODE + 1, f), in_len = fread(in, 1, IN + 1, stdin);
    if (code_len > CODE || in_len > IN) return fprintf(stderr, "shim_x86: code > 15 MiB or input > %ld bytes (the second argument allows more)\n", IN), 2;
    /* inaccessible page after the output block: an overrun faults */
    if (mprotect(out + OUT, 65536, PROT_NONE)) return fprintf(stderr, "shim_x86: no guard page\n"), 2;

    register long rdi __asm__("rdi") = (long)in, rsi __asm__("rsi") = in_len;
    register long rdx __asm__("rdx") = (long)work, r8 __asm__("r8") = (long)out, r9 __asm__("r9") = OUT;
    long top = (long)work + WORK, entry = (long)code;   /* in rax and rcx: never a register the trampoline writes */
    __asm__ volatile(
        "sub $128, %%rsp\n"             /* step over the red zone before pushing */
        "push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n"
        "mov %%rsp, %%rbx\n"            /* rbx is kept by the contract */
        "mov %%rax, %%rsp\n"
        "lea 1f(%%rip), %%r15\n"
        "jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n"
        "pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n"
        "add $128, %%rsp\n"
        : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+r"(r9), "+a"(top), "+c"(entry)
        :
        : "r10", "r11", "cc", "memory");

    long status = rdi, len = rsi;
    if (refused(code_len, status, len)) return 4;
    fprintf(stderr, "shim_x86: status %ld, %ld output bytes\n", status, len);
    if (status != 0 || len < 0 || len > OUT) return 1;
    accepted(code_len, in, in_len, len);
    if (fwrite(out, 1, len, stdout) != (size_t)len || fclose(stdout)) return fprintf(stderr, "shim_x86: write failed\n"), 3;
    return 0;
}
