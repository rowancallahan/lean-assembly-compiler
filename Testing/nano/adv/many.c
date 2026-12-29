/* many CODE.x86 PACK N > RESULT : a compiler (x86-64 code, as shim_x86.c) on many texts, a new process after a crash.  PACK: per text a 32-bit length and its bytes.  RESULT: per text 8 bytes: 0 refused, 1 crash, time limit (0.3 s of its own time, or MS=milliseconds) or a status
   that the contract does not know, else a hash of the code.  After N crashes it stops: the rest is 1.  Used by cmall.py; UNPROVEN GLUE; Linux x86-64.  cc -O2 many.c -o many */
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>
enum { CODE = 15 << 20, IN = 1 << 20, OUT = 15 << 20 };
static const unsigned long WORK = 0xC0000000UL - 0x88000000UL;
static unsigned char *at(unsigned long a, unsigned long n, int p) { void *q = mmap((void *)a, n, p, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0); assert(q == (void *)a); return q; }
static unsigned char *all(const char *n, long *len) { FILE *f = fopen(n, "rb"); assert(f && !fseek(f, 0, SEEK_END)); *len = ftell(f); rewind(f); unsigned char *b = malloc(*len + 1); assert(b && fread(b, 1, *len, f) == (size_t)*len); fclose(f); return b; }
int main(int argc, char **argv) {
    assert(argc == 4); long ms = getenv("MS") ? atol(getenv("MS")) : 300; assert(ms > 0); long crashes = atol(argv[3]); long n, m; unsigned char *c = all(argv[1], &n), *p = all(argv[2], &m); assert(n > 1000 && n <= CODE);
    unsigned char *code = at(0x80000000UL, CODE + 4096, 7), *in = at(0x81000000UL, IN + 4096, 3), *out = at(0x82000000UL, OUT, 3), *work = at(0x88000000UL, WORK, 3); memcpy(code, c, n);
    long K = 0; for (long i = 0; i < m; K++) { uint32_t k; memcpy(&k, p + i, 4); i += 4 + k; assert(i <= m && k <= IN); }
    uint64_t *r = mmap(0, 8 * K + 4096, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); assert(r != MAP_FAILED); struct rlimit z = {0, 0}; setrlimit(RLIMIT_CORE, &z); long *at_ = mmap(0, 4096, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); assert(at_ != MAP_FAILED);
    /* at_[0]: the text's place in PACK, at_[1]: its number.  One child runs text after text; if one crashes or takes too long, the next child goes on behind it (its result stays 1) */
    for (; at_[1] < K && crashes-- >= 0;) {
        pid_t w = fork(); assert(w >= 0);
        if (!w) for (;;) {
            if (at_[1] == K) _exit(0);
            uint32_t k; memcpy(&k, p + at_[0], 4); memcpy(in, p + at_[0] + 4, k); long j = at_[1]; r[j] = 1; at_[0] += 4 + k; at_[1]++; struct itimerval t = {{0, 0}, {ms / 1000, ms % 1000 * 1000}}; setitimer(ITIMER_VIRTUAL, &t, 0);
            register long rdi __asm__("rdi") = (long)in, rsi __asm__("rsi") = k, rdx __asm__("rdx") = (long)work, r8 __asm__("r8") = (long)out; long top = (long)work + WORK, entry = (long)code;
            __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
                "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n" : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+a"(top), "+c"(entry) : : "r9", "r10", "r11", "cc", "memory");
            if ((rdi == 0 || rdi == 1) && rsi >= 0 && rsi <= OUT) { uint64_t h = 1469598103934665603UL; for (long q = 0; q < rsi; q++) h = (h ^ out[q]) * 1099511628211UL; r[j] = rsi ? (h < 2 ? 2 : h) : 0; }
        }
        int s; assert(waitpid(w, &s, 0) == w); if (crashes < 0) for (; at_[1] < K; at_[1]++) r[at_[1]] = 1;
    }
    assert(fwrite(r, 8, K, stdout) == (size_t)K && !fflush(stdout)); return 0;
}
