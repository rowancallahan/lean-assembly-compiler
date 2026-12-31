/* SPDX-License-Identifier: GPL-2.0-only
   run86 CODE.x86 [TIMES] < REQUESTS > ANSWERS: runs machine code made by nano, with registers and memory as start/base.lean gives them. A request: its length (4 bytes, low one first), the input. An answer: the length, the output; 0xFFFFFFFF: the program gave up. TIMES: each one so often, the time on stderr. UNPROVEN test glue. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#define CODE 0x80000000ul
#define IN 0x81000000ul
#define OUT 0x83000000ul
#define WORK 0x88000000ul
#define TOP 0xA0000000ul
static uint64_t status, len, keep;
static void run(uint64_t n) {
  register uint64_t rdi asm("rdi") = IN, rsi asm("rsi") = n, rdx asm("rdx") = WORK, r8 asm("r8") = OUT, rax asm("rax") = TOP, rcx asm("rcx") = CODE;
  asm volatile("mov %%rsp, %[keep]\n push %%rbp\n push %%rbx\n mov %%rsp, %[keep]\n mov %[top], %%rsp\n lea 1f(%%rip), %%r15\n jmp *%[code]\n .balign 4\n 1: mov %[keep], %%rsp\n pop %%rbx\n pop %%rbp\n"
    : "+D"(rdi), "+S"(rsi), "+d"(rdx), "+r"(r8), [top] "+r"(rax), [code] "+r"(rcx), [keep] "+m"(keep) : : "r9", "r10", "r11", "r12", "r13", "r14", "r15", "memory", "cc", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
  status = rdi; len = rsi;
}
int main(int c, char **a) {
  assert(c >= 2); void *m = mmap((void *)CODE, TOP - CODE, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0); assert(m == (void *)CODE);
  FILE *f = fopen(a[1], "rb"); assert(f); size_t k = fread(m, 1, IN - CODE, f); assert(k > 0 && k < IN - CODE && feof(f)); fclose(f);
  int times = c > 2 ? atoi(a[2]) : 1; uint32_t n, r; struct timespec s, e; double sum = 0; long all = 0;
  while (fread(&n, 4, 1, stdin) == 1) {
    assert(n <= 1 << 20 && fread((void *)IN, 1, n, stdin) == n);
    clock_gettime(CLOCK_MONOTONIC, &s); for (int i = 0; i < times; i++) run(n); clock_gettime(CLOCK_MONOTONIC, &e); sum += (e.tv_sec - s.tv_sec) + (e.tv_nsec - s.tv_nsec) * 1e-9; all += times;
    r = (status == 0 || status == 1) ? (uint32_t)len : 0xFFFFFFFFu; if (status > 1 && status < (1ul << 32) - 8) { fprintf(stderr, "status %lu\n", status); return 1; }
    fwrite(&r, 4, 1, stdout); if (r != 0xFFFFFFFFu) fwrite((void *)OUT, 1, r, stdout);
  }
  if (times > 1) fprintf(stderr, "%.3f ms each\n", 1000 * sum / all);
  return 0;
}
