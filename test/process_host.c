// SPDX-License-Identifier: GPL-2.0-only
// process_host DIR: runs the programs of files/process/ under Linux as the sandbox would (SANDBOX.md there): the same addresses, a workspace that begins at block 777 of its disk; each `int 0x80` is caught by ptrace and answered here, none reaches Linux.
// Lines on stdin as for files_host: `OP IMAGE PATH ARGUMENT OUT`, OP write append delete rename mkdir rmdir: the writes and flushes go to OUT, the answer is ok or the reason. `cat IMAGE PATH - OUT`, `ls ..`: what is printed goes to OUT. `cp IMAGE FROM TO OUT` and `touch IMAGE PATH - OUT` are writes.
// PATH `!`: no word at all; for rename and cp ARGUMENT `!`: only one word; for delete mkdir rmdir touch cat ls each ARGUMENT but `-` is one word too many
// A flush before any write only asks whether there is one: it must come (touch may ask twice), and is not in OUT. With NOFLUSH in the environment it is refused: then the answer must be noflush, or a refusal that comes earlier, and nothing is written.
// With a sixth word K on the line, the K-th request for the disk (block or flush) is answered with 2, an error, and so is every later one. Then no write may follow, and the answer is noflush (it was the first flush), error (nothing was written before) or unsure; a write that failed is not in OUT. With -K only writes and flushes are counted, and a read fails if one of these did before. With fewer requests nothing is different.
// Any request that the program should not make is an error here: another number, an address that is not its own, a block outside of its workspace, more than 2 seconds or 100000 requests. UNPROVEN test glue.
#define _GNU_SOURCE
#include <assert.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>
#undef NDEBUG
#ifndef PTRACE_SYSEMU
#define PTRACE_SYSEMU 31
#endif
typedef unsigned char u8; typedef unsigned long u64;
enum { AT = 777 };
static const struct { u64 at, size; int w; } A[] = {{0x80000000, 0x200000, 0}, {0x81000000, 0x200000, 0}, {0x82000000, 0x1000000, 1}, {0x88000000, 0x2C00000, 1}};
static const char *names[] = {"write", "append", "delete", "rename", "mkdir", "rmdir", "cp", "touch", "cat", "ls"}, *progs[] = {"save", "add", "rm", "mv", "mkdir", "rmdir", "cp", "touch", "cat", "ls"};
static u8 *map(u64 a, u64 n, int shared) { u8 *p = mmap((void *)a, n, PROT_READ | PROT_WRITE | PROT_EXEC, (shared ? MAP_SHARED : MAP_PRIVATE) | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0); assert(p == (u8 *)a); return p; }
static u8 *file(const char *name, u64 *n) { int f = open(name, O_RDONLY); struct stat s; assert(f >= 0 && fstat(f, &s) == 0); *n = s.st_size; u8 *p = *n ? mmap(0, *n, PROT_READ, MAP_PRIVATE, f, 0) : 0; assert(p != MAP_FAILED); close(f); return p; }
static int own(u64 a, u64 n, int w) { for (int i = 0; i < 4; i++) if (a >= A[i].at && a + n <= A[i].at + A[i].size && a + n >= a && (!w || A[i].w)) return 1; return 0; }
int main(int argc, char **argv) {
    static char line[200000], cmd[16], img[4096], path[60000], arg[60000], to[4096], text[1 << 21]; assert(argc == 2);
    while (fgets(line, sizeof line, stdin)) {
        int broken = 0; assert(sscanf(line, "%15s %4095s %59999s %59999s %4095s %d", cmd, img, path, arg, to, &broken) >= 5); int op = 0; while (op < 10 && strcmp(cmd, names[op])) op++; assert(op < 10);
        u64 size, z, blocks, said = 0; u8 *D = file(img, &size); blocks = size / 512; char prog[4200]; snprintf(prog, sizeof prog, "%s/%s", argv[1], progs[op]); u8 *c = file(prog, &z); FILE *o = fopen(to, "wb"); assert(c && o);
        for (int i = 0; i < 4; i++) map(A[i].at, A[i].size, 1);      // new and zero for each program
        memcpy((void *)A[0].at, c, z); munmap(c, z); u64 *R = (u64 *)0x801FF100; R[0] = 1; R[2] = AT; R[3] = blocks; if (op < 8) R[1] = 1, R[18] = AT, R[19] = blocks;
        u8 *in = (u8 *)A[1].at, *p = in; p = (u8 *)stpcpy((char *)p, path) + 1; if (op == 3 || op == 6 ? strcmp(arg, "!") : op > 1 && strcmp(arg, "-")) p = (u8 *)stpcpy((char *)p, arg) + 1; if (!strcmp(path, "!")) p = in;
        if (op < 2) { u64 n; u8 *C = file(arg, &n); if (n) { assert(n < 2000000 && C[n - 1] == '\n' && !memchr(C, 0, n)); memcpy(p, C, n - 1); p += n; munmap(C, n); } }      // one word; the program ends it with a new line
        u64 len = p - in; pid_t pid = fork(); assert(pid >= 0);
        if (!pid) {
            struct rlimit t = {2, 2}; assert(setrlimit(RLIMIT_CPU, &t) == 0 && ptrace(PTRACE_TRACEME, 0, 0, 0) == 0); mprotect((void *)A[0].at, A[0].size, PROT_READ | PROT_EXEC); mprotect((void *)A[1].at, A[1].size, PROT_READ); raise(SIGSTOP);
            __asm__ volatile("mov %0, %%rsi\n mov $0x81000000, %%edi\n mov $0x82000000, %%r8d\n mov $0x88000000, %%edx\n mov $0x8AC00000, %%eax\n mov %%rax, %%rsp\n mov $0x80000000, %%ecx\n jmp *%%rcx" : : "r"(len) : "rdi", "r8", "rdx", "rax", "rcx", "rsi", "memory");
        }
        int s, end = -1, asked = 0, first = 1, disk = 0, wrote = 0; const char *want = 0; const int no = getenv("NOFLUSH") != 0; assert(waitpid(pid, &s, 0) == pid && WIFSTOPPED(s) && WSTOPSIG(s) == SIGSTOP); u64 *W = calloc(blocks, sizeof *W); u8 *last = 0; u64 nw = 0; (void)last;
        while (end < 0) {
            assert(++asked < 100000);
            assert(ptrace(PTRACE_SYSEMU, pid, 0, 0) == 0 && waitpid(pid, &s, 0) == pid); struct user_regs_struct r; if (!WIFSTOPPED(s) || WSTOPSIG(s) != SIGTRAP) { if (WIFSTOPPED(s)) { ptrace(PTRACE_GETREGS, pid, 0, &r); fprintf(stderr, "signal %d at %llx: %s", WSTOPSIG(s), r.rip, line); kill(pid, SIGKILL); } abort(); }
            assert(ptrace(PTRACE_GETREGS, pid, 0, &r) == 0); u64 k = r.orig_rax, a = r.rdi, b = r.rsi; assert(r.rip >= A[0].at && r.rip < A[0].at + A[0].size);
            if (k == 0) { end = a & 255; break; }
            if (broken && (k == 1 || k == 2 || k == 5) && (disk += broken > 0 || k != 1) >= abs(broken)) {
                assert(k != 2 || !want); if (!want) want = k == 5 && !wrote ? "noflush" : wrote || k == 2 ? "unsure" : "error"; assert(k == 5 ? op < 8 : a >= AT && a - AT < blocks);
                r.rax = 2; assert(ptrace(PTRACE_SETREGS, pid, 0, &r) == 0); continue;
            }
            if (k == 1 || k == 2) {
                assert(a >= AT && a - AT < blocks && own(b, 512, k == 1)); a -= AT;
                if (k == 1) { assert(!W[a]); memcpy((void *)b, D + 512 * a, 512); }      // it never reads what it wrote: files_host could not show that
                else { assert(op < 8 && !first && !no); W[a] = ++nw; wrote = 1; u8 h[5] = {1, a, a >> 8, a >> 16, a >> 24}; assert(fwrite(h, 1, 5, o) == 5 && fwrite((void *)b, 1, 512, o) == 512); }
            } else if (k == 3) { assert(b <= 4096 && own(a, b, 0) && said + b < sizeof text); memcpy(text + said, (void *)a, b); said += b; }
            else if (k == 5) {
                assert(op < 8); if (no) { assert(first); r.rax = 1; assert(ptrace(PTRACE_SETREGS, pid, 0, &r) == 0); first = 0; continue; }
                first = 0; if (wrote) putc(0, o); memset(W, 0, blocks * sizeof *W); } else { fprintf(stderr, "request %lu\n", k); abort(); }
            r.rax = 0; assert(ptrace(PTRACE_SETREGS, pid, 0, &r) == 0);
        }
        kill(pid, SIGKILL); assert(waitpid(pid, &s, 0) == pid); free(W); munmap(D, size); for (int i = 0; i < 4; i++) munmap((void *)A[i].at, A[i].size);
        if (op > 7 && !end) assert(fwrite(text, 1, said, o) == said);
        assert(fclose(o) == 0); static const struct { const char *begin, *why; } T[] = {{"nothing changed: this disk is damaged", "damaged"}, {"nothing changed: this name stands twice", "twice"}, {"nothing changed: no such file", "illegal"}, {"nothing changed: not enough", "full"}, {"nothing changed: this directory cannot", "crowded"}, {"nothing changed: the file has more", "tooLong"}, {"too long", "tooLong"}, {"this cannot be a name", "illegal"}, {"more words than", "many"}, {"a name is missing", "missing"}, {"more than 255 names", "deep"}, {"a file gets another name only", "illegal"}, {"no such file or directory", "nothing"}, {"nothing changed: this disk does not say", "noflush"}, {"nothing changed: the disk reports", "error"}, {"the disk reports", "error"}, {"not finished: the disk reports", "unsure"}};
        if (!end) { assert(!want); puts("ok"); } else { text[said] = 0; int i = 0; while (i < 17 && strncmp(text, T[i].begin, strlen(T[i].begin))) i++; if (i == 17) { fprintf(stderr, "it said: %s", text); abort(); } assert(!want || !strcmp(T[i].why, want)); puts(T[i].why); }
        fflush(stdout);
    }
}
