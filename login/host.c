// SPDX-License-Identifier: GPL-2.0-only
// host CODE.x86 [N]: runs a nano program as the base of the sandbox does, on messages from stdin: 4 bytes length, then the input; the same form comes out. With N: each one N times, and the nanoseconds of one run go to stderr. UNPROVEN test glue.
#define _GNU_SOURCE
#include <assert.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#undef NDEBUG
typedef unsigned char u8; typedef unsigned long u64;
enum { IN = 1 << 20, OUT = 16 << 20 }; static const u64 WORK = 208ul << 20;      // as the base gives it: WORK to TOP in sandbox/base.lean
static u8 *map(u64 a, u64 n, int x) { u8 *p = mmap((void *)a, n, PROT_READ | PROT_WRITE | (x ? PROT_EXEC : 0), MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0); assert(p == (u8 *)a); return p; }
static u8 *code, *in, *out, *work;
static u64 run(u64 n) {
    register u64 rdi __asm__("rdi") = (u64)in, rsi __asm__("rsi") = n, rdx __asm__("rdx") = (u64)work, r8 __asm__("r8") = (u64)out; u64 top = (u64)work + WORK, entry = (u64)code;
    __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n" : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+a"(top), "+c"(entry) : : "r9", "r10", "r11", "cc", "memory");
    if (rdi > 1) fprintf(stderr, "status %ld\n", (long)rdi);
    assert((rdi == 0 && 0 < rsi && rsi <= OUT) || (rdi == 1 && rsi == 0)); return rsi;      // 1: nothing came out; the base stops the machine then
}
int main(int argc, char **argv) {
    assert(argc == 2 || argc == 3); long times = argc == 3 ? atol(argv[2]) : 1; assert(times > 0);
    code = map(0x80000000, IN, 1); in = map(0x81000000, IN, 0); out = map(0x82000000, OUT, 0); work = map(0x100000000, WORK, 0);
    int f = open(argv[1], O_RDONLY); assert(f >= 0); long c = read(f, code, IN); assert(c > 0 && c < IN); close(f);
    unsigned n; while (fread(&n, 4, 1, stdin) == 1) {
        assert(n <= IN && fread(in, 1, n, stdin) == n); struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a); unsigned k = 0; for (long i = 0; i < times; i++) k = run(n); clock_gettime(CLOCK_MONOTONIC, &b);
        if (argc == 3) fprintf(stderr, "%ld\n", ((b.tv_sec - a.tv_sec) * 1000000000 + b.tv_nsec - a.tv_nsec) / times);
        assert(fwrite(&k, 4, 1, stdout) == 1 && fwrite(out, 1, k, stdout) == k);
    }
    assert(feof(stdin)); return 0;
}
