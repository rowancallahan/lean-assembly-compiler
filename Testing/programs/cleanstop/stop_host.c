/* stop_host CODE WORKLEN OUTLEN [OUTFILE [ROOM]] < input : one call of nano's code with every other byte watched. UNPROVEN GLUE.
   One mapping at 0x90000000: guard | input | guard | output (OUTLEN) | guard | work (WORKLEN) | guard, all bytes outside
   the input filled with a pattern. Kept registers are loaded with known values. Prints
     status LEN outside=N out=N kept=N
   outside: bytes changed outside the work block and outside the first LEN bytes of the output block (guards, input, rest
   of the output block); out: bytes changed in the whole output block; kept: kept registers changed.
   With OUTFILE the first LEN bytes of the output go there, and the work block is not zero at the start: a program that
   reads a word before it wrote it is noticed. ROOM: what the code is told as the length of the output block (OUTLEN); another number breaks the
   contract and is there to see that the code obeys the register. The page right behind the output block is inaccessible during the call. */
#define _GNU_SOURCE
#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#if defined(__x86_64__)
enum { NK = 1 };                  /* x86Mapping.kept: rbx, rsp (rsp is slot NK) */
#elif defined(__aarch64__)
enum { NK = 11 };                 /* x19..x29, then sp */
#else
enum { NK = 14 };                 /* gp tp s0..s11, then sp */
#endif
struct ctx { long code, in, inlen, work, top, out, status, len, kept[16], save[16], outlen; } C;         /* outlen: byte 320 */
void tramp(void);
#if defined(__x86_64__)
__asm__(".text\n.globl tramp\ntramp:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n"
  " lea C(%rip), %rax\n mov %rsp, 192(%rax)\n mov 0(%rax), %rcx\n mov 8(%rax), %rdi\n mov 16(%rax), %rsi\n"
  " mov 24(%rax), %rdx\n mov 40(%rax), %r8\n mov 320(%rax), %r9\n mov 64(%rax), %rbx\n mov 32(%rax), %rsp\n lea 1f(%rip), %r15\n jmp *%rcx\n"
  "1: lea C(%rip), %rax\n mov %rdi, 48(%rax)\n mov %rsi, 56(%rax)\n mov %rbx, 64(%rax)\n mov %rsp, 72(%rax)\n"
  " mov 192(%rax), %rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
#elif defined(__aarch64__)
__asm__(".text\n.globl tramp\ntramp:\n adrp x9, C\n add x9, x9, :lo12:C\n add x10, x9, #192\n"
  " stp x19, x20, [x10]\n stp x21, x22, [x10,#16]\n stp x23, x24, [x10,#32]\n stp x25, x26, [x10,#48]\n stp x27, x28, [x10,#64]\n stp x29, x30, [x10,#80]\n"
  " mov x11, sp\n str x11, [x10,#96]\n add x10, x9, #64\n"
  " ldp x19, x20, [x10]\n ldp x21, x22, [x10,#16]\n ldp x23, x24, [x10,#32]\n ldp x25, x26, [x10,#48]\n ldp x27, x28, [x10,#64]\n ldr x29, [x10,#80]\n"
  " ldr x12, [x9]\n ldr x0, [x9,#8]\n ldr x1, [x9,#16]\n ldr x2, [x9,#24]\n ldr x4, [x9,#32]\n ldr x3, [x9,#40]\n ldr x14, [x9,#320]\n mov sp, x4\n blr x12\n"
  " adrp x9, C\n add x9, x9, :lo12:C\n str x0, [x9,#48]\n str x1, [x9,#56]\n add x10, x9, #64\n"
  " stp x19, x20, [x10]\n stp x21, x22, [x10,#16]\n stp x23, x24, [x10,#32]\n stp x25, x26, [x10,#48]\n stp x27, x28, [x10,#64]\n str x29, [x10,#80]\n"
  " mov x11, sp\n str x11, [x10,#88]\n add x10, x9, #192\n"
  " ldp x19, x20, [x10]\n ldp x21, x22, [x10,#16]\n ldp x23, x24, [x10,#32]\n ldp x25, x26, [x10,#48]\n ldp x27, x28, [x10,#64]\n ldp x29, x30, [x10,#80]\n"
  " ldr x11, [x10,#96]\n mov sp, x11\n ret\n");
#else
#define R(op, o) \
  " " op " gp, " #o "+0(t0)\n " op " tp, " #o "+8(t0)\n " op " s0, " #o "+16(t0)\n " op " s1, " #o "+24(t0)\n" \
  " " op " s2, " #o "+32(t0)\n " op " s3, " #o "+40(t0)\n " op " s4, " #o "+48(t0)\n " op " s5, " #o "+56(t0)\n" \
  " " op " s6, " #o "+64(t0)\n " op " s7, " #o "+72(t0)\n " op " s8, " #o "+80(t0)\n " op " s9, " #o "+88(t0)\n" \
  " " op " s10, " #o "+96(t0)\n " op " s11, " #o "+104(t0)\n " op " sp, " #o "+112(t0)\n"
__asm__(".text\n.option push\n.option norelax\n.globl tramp\ntramp:\n lla t0, C\n sd ra, 312(t0)\n" R("sd", 192)
  " ld a0, 8(t0)\n ld a1, 16(t0)\n ld a2, 24(t0)\n ld a3, 40(t0)\n ld a4, 320(t0)\n ld t1, 0(t0)\n" R("ld", 64) " jalr ra, t1, 0\n"
  " lla t0, C\n sd a0, 48(t0)\n sd a1, 56(t0)\n" R("sd", 64) R("ld", 192) " ld ra, 312(t0)\n ret\n.option pop\n");
#endif

enum { P = 65536, G = 1 << 20, IN = 1 << 20, CODE = 15 << 20 };
static unsigned char pat(long i) { return (unsigned char)(i * 131 + (i >> 8) * 17 + 7); }
int main(int argc, char **argv) {
    assert(argc >= 4 && argc <= 6 && offsetof(struct ctx, outlen) == 320);
    long wl = atol(argv[2]), ol = atol(argv[3]), n = 0, r;
    long pin = G, pout = ((pin + IN + G + ol + P - 1) & -P) - ol, pwork = pout + ol + G, total = pwork + wl + G;
    unsigned char *code = mmap((void *)0x80000000UL, CODE, 7, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    unsigned char *b = mmap((void *)0x90000000UL, total, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    assert(code == (void *)0x80000000UL && b == (void *)0x90000000UL && total < 0x30000000L);
    FILE *f = fopen(argv[1], "rb"); assert(f);
    long cl = fread(code, 1, CODE, f); assert(cl > 0 && cl < CODE);
    __builtin___clear_cache((char *)code, (char *)code + cl);
    for (long i = 0; i < pwork; i++) b[i] = pat(i);
    for (long i = pwork + wl; i < total; i++) b[i] = pat(i);
    while (n < IN && (r = fread(b + pin + n, 1, IN - n, stdin)) > 0) n += r;
    if (argc >= 5) for (long i = pwork; i < pwork + wl; i++) b[i] = 0xa5;
    unsigned char *inp = malloc(n + 1); assert(inp); memcpy(inp, b + pin, n);
    C.code = (long)code; C.in = (long)b + pin; C.inlen = n; C.work = (long)b + pwork; C.top = C.work + wl; C.out = (long)b + pout;
    for (int i = 0; i < NK; i++) C.kept[i] = (0x0a5a000000001111L + i);
    C.kept[NK] = C.top;
    C.outlen = argc == 6 ? atol(argv[5]) : ol;
    assert(!mprotect(b + pout + ol, P, PROT_NONE));          /* the page right behind the output block: a write or a read there ends the program */
    tramp();
    assert(!mprotect(b + pout + ol, P, PROT_READ | PROT_WRITE));
    long outside = 0, out = 0, kept = C.kept[NK] != C.top;
    for (int i = 0; i < NK; i++) kept += C.kept[i] != (0x0a5a000000001111L + i);
    for (long i = 0; i < total; i++) {
        if (i == pwork) i = pwork + wl;
        unsigned char want = i >= pin && i < pin + n ? inp[i - pin] : pat(i);
        if (b[i] == want) continue;
        if (i >= pout && i < pout + ol) out++;
        if (!(i >= pout && i < pout + C.len && i < pout + ol)) outside++;
    }
    printf("%ld %ld outside=%ld out=%ld kept=%ld\n", C.status, C.len, outside, out, kept);
    if (argc >= 5) { FILE *o = fopen(argv[4], "wb"); assert(o && C.len <= ol && (long)fwrite(b + pout, 1, C.len, o) == C.len && !fclose(o)); }
    return 0;
}
