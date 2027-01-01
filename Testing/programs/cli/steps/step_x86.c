/* step_x86: runs a step of steps/*.lean over all of stdin, piece by piece (Linux x86-64; Testing/notes/STREAMING.md). UNPROVEN GLUE, as cli_x86.c, from which the start of the code is taken.
   The input block: the number of arguments, each argument and a 0 byte; 1 if the input has ended, else 0; the length of the state in 4 bytes, high one first; the state; the piece.
   The output block: what comes out, the new state, its length in 4 bytes, the exit status. If the status is not 0, that is the end.
   A step that stops (no memory, a full list, output that does not fit) has given nothing out, and the old state is still here: it gets half the piece. If one byte is too much, the program ends with status 3.
   With -DCUTS the lengths of the pieces come from the variable CUTS, "3,0,1", again and again; and stderr says how often a step stopped.
   cc -O2 -DBLOB='"x.x86"' step_x86.c -o tool */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#define MUST(c) do { if (!(c)) { fprintf(stderr, "stopped: %s\n", #c); exit(3); } } while (0)
__asm__(".section .rodata\n.globl blob, blob_end\nblob: .incbin \"" BLOB "\"\nblob_end: .byte 0\n.text\n");
extern const unsigned char blob[], blob_end[];
#ifndef ROOM
#define ROOM OUT          /* what a step may write; the test makes it small, so that steps stop */
#endif
enum { CODE = 15 << 20, IN = 1 << 20, OUT = 108 << 20, PIECE = 1 << 16, STATE = 1 << 16 };
static const unsigned long WORK = 0xC0000000UL - 0x8A000000UL;
static unsigned char *code, *in, *out, *work, state[STATE], piece[PIECE];
static long args, states, stops;
static unsigned char *at(unsigned long a, unsigned long n, int prot) { void *p = mmap((void *)a, n, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0); MUST(p == (void *)a); return p; }
/* one step: 0 if it stopped */
static int step(int end, const unsigned char *p, long n) {
    long k = args; MUST(k + 5 + states + n <= IN);
    in[k++] = end; for (int i = 24; i >= 0; i -= 8) in[k++] = states >> i;
    memcpy(in + k, state, states); k += states; memcpy(in + k, p, n); k += n;
    register long rdi __asm__("rdi") = (long)in, rsi __asm__("rsi") = k, rdx __asm__("rdx") = (long)work, r8 __asm__("r8") = (long)out, r9 __asm__("r9") = ROOM;
    long top = (long)work + WORK, entry = (long)code;
    __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n"
        "lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n"
        : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+r"(r9), "+a"(top), "+c"(entry) : : "r10", "r11", "cc", "memory");
    if (rdi < 0) { stops++; return 0; }      /* a stop: an errno number, negated */
    MUST(rdi == 0 && rsi >= 5 && rsi <= OUT);
    unsigned char *e = out + rsi - 5; long z = (long)e[0] << 24 | e[1] << 16 | e[2] << 8 | e[3]; MUST(z <= STATE && z <= rsi - 5);
    for (long o = 0, m = rsi - 5 - z; o < m;) { long w = write(1, out + o, m - o); MUST(w > 0); o += w; }
    memcpy(state, e - z, z); states = z;
    if (e[4]) exit(e[4]);
    return 1;
}
int main(int argc, char **argv) {
    code = at(0x80000000UL, CODE + 4096, PROT_READ | PROT_WRITE | PROT_EXEC); in = at(0x81000000UL, IN + 4096, PROT_READ | PROT_WRITE);
    out = at(0x82000000UL, OUT, PROT_READ | PROT_WRITE); work = at(0x8A000000UL, WORK, PROT_READ | PROT_WRITE);
    memcpy(code, blob, blob_end - blob); MUST(argc <= 256);
    in[args++] = argc - 1;
    for (int i = 1; i < argc; i++) { long z = strlen(argv[i]) + 1; MUST(args + z <= IN / 2); memcpy(in + args, argv[i], z); args += z; }
#ifdef CUTS
    const char *all = getenv("CUTS"), *cut = all; MUST(all);
#endif
    MUST(step(0, piece, 0));      /* wrong arguments are refused before anything is read */
    for (;;) {
        long want = PIECE;
#ifdef CUTS
        want = strtol(cut, (char **)&cut, 10); cut = *cut == ',' ? cut + 1 : all; MUST(want >= 0 && want <= PIECE);
        if (want == 0) { MUST(step(0, piece, 0)); continue; }
#endif
        long n = read(0, piece, want); MUST(n >= 0); if (n == 0) break;
        for (long o = 0, z = n; o < n;) { if (z > n - o) z = n - o; if (step(0, piece + o, z)) o += z; else { MUST(z > 1); z /= 2; } }
    }
    MUST(step(1, piece, 0));
#ifdef CUTS
    fprintf(stderr, "stops %ld\n", stops);
#endif
    return 0;
}
