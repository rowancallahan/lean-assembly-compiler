/* cli_x86: one of the tools as a normal program (Linux x86-64). UNPROVEN GLUE: Testing/nano/v2self/run/shim/shim_x86.c with arguments and the code inside.
   The input block: with COUNT=1 the number of arguments in one byte; every argument and a 0 byte; then, for each of the last FILES arguments (-1: all of them, and `-` if there is none), which are file names (`-` is stdin) and are in the first part only with NAMES=1, its length in
   4 bytes, high one first, and its bytes; then stdin (STDIN=1). Exit status: STATUS=1: the first output byte, which is not printed; else 0, or EMPTY if the output is empty.
   2: this file cannot start the code (too much input, no such file), 3: the code stopped (memory, capacity).
   cc -O2 -DCODE_FILE='"x.bin"' -DSTDIN=1 -DEMPTY=0 -DFILES=0 -DSTATUS=0 -DCOUNT=0 -DNAMES=0 cli_x86.c -o tool */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
__asm__(".section .rodata\n.globl blob, blob_end\nblob: .incbin \"" CODE_FILE "\"\nblob_end: .byte 0\n.text\n");
extern const unsigned char blob[], blob_end[];
enum { CODE = 15 << 20, IN = 1 << 20, OUT = 15 << 20 };
static const unsigned long WORK = 0xC0000000UL - 0x88000000UL;
static unsigned char *at(unsigned long a, unsigned long n, int prot) {
    void *p = mmap((void *)a, n, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0);
    return p == (void *)a ? p : 0;
}
static int die(const char *s) { fprintf(stderr, "%s\n", s); return 2; }
int main(int argc, char **argv) {
    unsigned char *code = at(0x80000000UL, CODE + 4096, PROT_READ | PROT_WRITE | PROT_EXEC), *in = at(0x81000000UL, IN + 4096, PROT_READ | PROT_WRITE);
    unsigned char *out = at(0x82000000UL, OUT, PROT_READ | PROT_WRITE), *work = at(0x88000000UL, WORK, PROT_READ | PROT_WRITE);
    if (!code || !in || !out || !work) return die("cannot map the blocks");
    long n = 0;
    char *only[] = {argv[0], "-"};
    if (FILES < 0 && argc == 1) argc = 2, argv = only;
    int files = FILES < 0 ? argc - 1 : FILES;
    if (argc - 1 < files) return die("missing file name");
    if (argc - 1 > 255 && FILES >= 0) return die("more than 255 arguments");
    int words = argc - 1 - (NAMES ? 0 : files);
    if (COUNT) in[n++] = words;
    for (int i = 1; i <= words; i++) { long k = strlen(argv[i]) + 1; if (n + k > IN) return die("input over 1 MiB"); memcpy(in + n, argv[i], k); n += k; }
    for (int i = argc - files; i < argc; i++) {
        FILE *f = strcmp(argv[i], "-") ? fopen(argv[i], "rb") : stdin;
        if (!f || n + 4 > IN) return die("cannot read a file, or input over 1 MiB");
        long k = fread(in + n + 4, 1, IN - n - 3, f);
        if (ferror(f) || n + 4 + k > IN) return die("cannot read a file, or input over 1 MiB");
        in[n] = k >> 24, in[n + 1] = k >> 16, in[n + 2] = k >> 8, in[n + 3] = k; n += 4 + k;
    }
    if (STDIN) n += fread(in + n, 1, IN + 1 - n, stdin);
    if (n > IN) return die("input over 1 MiB");
    memcpy(code, blob, blob_end - blob);
    register long rdi __asm__("rdi") = (long)in, rsi __asm__("rsi") = n, rdx __asm__("rdx") = (long)work, r8 __asm__("r8") = (long)out;
    long top = (long)work + WORK, entry = (long)code;
    __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n"
        "lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n"
        : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+a"(top), "+c"(entry) : : "r9", "r10", "r11", "cc", "memory");
    if ((rdi != 0 && rdi != 1) || rsi < 0 || rsi > OUT) { fprintf(stderr, "stopped, status %ld\n", (long)rdi); return 3; }
    if (STATUS && rsi < 1) return die("no status byte");
    if (fwrite(out + STATUS, 1, rsi - STATUS, stdout) != (size_t)(rsi - STATUS) || fclose(stdout)) return die("write failed");
    return STATUS ? out[0] : rsi ? 0 : EMPTY;
}
