/* cli_x86: one or more of the tools as a normal program (Linux x86-64). UNPROVEN GLUE: Testing/nano/v2self/run/shim/shim_x86.c with arguments and the code inside.
   TABLE_FILE has a line for each tool: T(name, "file with the code", stdin, empty, files, status, count, names, rest). With more than one tool (nanobox) the name this program is called
   with picks the tool, else the first argument does.
   The input block: with count=1 the number of arguments in one byte; every argument and a 0 byte; then, for each of the last `files` arguments (-1: all of them, and `-` if there is
   none), which are file names (`-` is stdin) and are in the first part only with names=1, its length in 4 bytes, high one first, and its bytes; then stdin (stdin=1).
   files=-2: the files are the operands, without the first one if none of the option letters in the first word of `rest` was given; the second word is getopt's list of the options.
   Exit status: status=1: the first output byte, which is not printed; 2: the last one; 3: the last one, and if the byte before it is 1, the output is the reason why the program stopped
   and goes to stderr (0: to stdout); else 0, or `empty` if the output is empty.
   2: this file cannot start the code (too much input, no such file), 3: the code stopped (memory, capacity).
   cc -O2 -DTABLE_FILE='"x.inc"' cli_x86.c -o tool */
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#define T(name, file, a, b, c, d, e, f, g) __asm__(".section .rodata\n.globl code_" #name ", end_" #name "\ncode_" #name ": .incbin \"" file "\"\nend_" #name ": .byte 0\n.text\n"); extern const unsigned char code_##name[], end_##name[];
#include TABLE_FILE
#undef T
#define T(name, file, a, b, c, d, e, f, g) {#name, code_##name, end_##name, a, b, c, d, e, f, g},
static const struct { const char *name; const unsigned char *blob, *end; int in, empty, files, status, count, names; const char *rest; } tools[] = {
#include TABLE_FILE
};
enum { TOOLS = sizeof tools / sizeof *tools };
static int find(const char *path) {
    const char *s = strrchr(path, '/');
    for (int k = 0; k < TOOLS; k++) if (!strcmp(s ? s + 1 : path, tools[k].name)) return k;
    return -1;
}
enum { CODE = 15 << 20, IN = 1 << 20, OUT = 108 << 20 };   /* OUT: an eighth of WORK, the most a program can put out */
static const unsigned long WORK = 0xC0000000UL - 0x8A000000UL;
static unsigned char *at(unsigned long a, unsigned long n, int prot) {
    void *p = mmap((void *)a, n, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0);
    return p == (void *)a ? p : 0;
}
static int die(const char *s) { fprintf(stderr, "%s\n", s); return 2; }
// how many of the last arguments are files; -1 for a wrong option: the program sees it too
static int after(int argc, char **argv, const char *rest) {
    const char *list = strchr(rest, ' ') + 1; char order[80] = "+"; int c, skip = 1;
    if (strlen(list) > 70) return -1;
    strcat(order, list), opterr = 0, optind = 1;
    while ((c = getopt(argc, argv, order)) != -1) { if (c == '?') return -1; if (memchr(rest, c, list - 1 - rest)) skip = 0; }
    return argc - optind - skip;
}
int main(int argc, char **argv) {
    int k = TOOLS == 1 ? 0 : find(argv[0]);
    if (k < 0 && argc > 1) argv++, argc--, k = find(argv[0]);
    if (k < 0) { fprintf(stderr, "usage: nanobox TOOL [ARGUMENT ..]; the tools:"); for (k = 0; k < TOOLS; k++) fprintf(stderr, " %s", tools[k].name); fprintf(stderr, "\n"); return 2; }
    const int STDIN = tools[k].in, EMPTY = tools[k].empty, FILES = tools[k].files, STATUS = tools[k].status, COUNT = tools[k].count, NAMES = tools[k].names;
    unsigned char *code = at(0x80000000UL, CODE + 4096, PROT_READ | PROT_WRITE | PROT_EXEC), *in = at(0x81000000UL, IN + 4096, PROT_READ | PROT_WRITE);
    unsigned char *out = at(0x82000000UL, OUT, PROT_READ | PROT_WRITE), *work = at(0x8A000000UL, WORK, PROT_READ | PROT_WRITE);
    if (!code || !in || !out || !work) return die("cannot map the blocks");
    long n = 0;
    char *only[] = {argv[0], "-"};
    if (FILES == -1 && argc == 1) argc = 2, argv = only;
    int files = FILES == -2 ? after(argc, argv, tools[k].rest) : FILES < 0 ? argc - 1 : FILES;
    const int none = FILES == -2 && files < 0, words = argc - 1 - (NAMES || none ? 0 : files);  // none: not even the first operand, or a wrong option
    if (FILES == -2 && files == 0) files = 1, argv[argc++] = "-";  // no file: stdin; it is not among the words
    if (none) files = 0;  // the program sees that
    if (argc - 1 < files) return die("missing file name");
    if (words > 255) return die("more than 255 arguments");
    if (COUNT) in[n++] = words;
    for (int i = 1; i <= words; i++) { long z = strlen(argv[i]) + 1; if (n + z > IN) return die("input over 1 MiB"); memcpy(in + n, argv[i], z); n += z; }
    for (int i = argc - files; i < argc; i++) {
        FILE *f = strcmp(argv[i], "-") ? fopen(argv[i], "rb") : stdin;
        if (!f || n + 4 > IN) return die("cannot read a file, or input over 1 MiB");
        long z = fread(in + n + 4, 1, IN - n - 3, f);
        if (ferror(f) || n + 4 + z > IN) return die("cannot read a file, or input over 1 MiB");
        in[n] = z >> 24, in[n + 1] = z >> 16, in[n + 2] = z >> 8, in[n + 3] = z; n += 4 + z;
    }
    if (STDIN) n += fread(in + n, 1, IN + 1 - n, stdin);
    if (n > IN) return die("input over 1 MiB");
    memcpy(code, tools[k].blob, tools[k].end - tools[k].blob);
    register long rdi __asm__("rdi") = (long)in, rsi __asm__("rsi") = n, rdx __asm__("rdx") = (long)work, r8 __asm__("r8") = (long)out, r9 __asm__("r9") = OUT;
    long top = (long)work + WORK, entry = (long)code;
    __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n"
        "lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n"
        : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+r"(r9), "+a"(top), "+c"(entry) : : "r10", "r11", "cc", "memory");
    if ((rdi != 0 && rdi != 1) || rsi < 0 || rsi > OUT) { fprintf(stderr, "stopped, status %ld\n", (long)rdi); return 3; }
    const int FIRST = STATUS == 1, code1 = !STATUS ? rsi ? 0 : EMPTY : rsi < 1 ? 0 : out[FIRST ? 0 : rsi - 1];
    const long extra = STATUS == 3 ? 2 : !!STATUS;
    if (rsi < extra) return die("no status byte");
    if (STATUS == 3 && out[rsi - 2] > 1) return die("neither a result nor a reason");
    FILE *to = STATUS == 3 && out[rsi - 2] ? stderr : stdout;
    if (fwrite(out + FIRST, 1, rsi - extra, to) != (size_t)(rsi - extra) || fclose(to)) return die("write failed");
    return code1;
}
