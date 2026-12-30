// SPDX-License-Identifier: GPL-2.0-only
// files_host CODE.x86: runs a nano program of files/nano/ in rounds, as a process of the sandbox would, on disk images, with the lines of files_run.lean on stdin: `OP IMAGE PATH ARGUMENT OUT`. It changes no image: the writes and flushes go to OUT. `time-OP ..` also says how many rounds, sectors and milliseconds. Every limit is asserted. UNPROVEN test glue.
#define _GNU_SOURCE
#include <assert.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#undef NDEBUG
typedef unsigned char u8; typedef unsigned long u64;
enum { IN = 1 << 20, OUT = 16 << 20 }; static const u64 WORK = 44ul << 20;      // as a process of the sandbox has it
static u8 *map(u64 a, u64 n) { u8 *p = mmap((void *)a, n, PROT_READ | PROT_WRITE | (a == 0x80000000 ? PROT_EXEC : 0), MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0); assert(p == (u8 *)a); return p; }
static u8 *code, *in, *out, *work;
static u64 run(u64 n) {      // the program on n bytes; how many come out
    register u64 rdi __asm__("rdi") = (u64)in, rsi __asm__("rsi") = n, rdx __asm__("rdx") = (u64)work, r8 __asm__("r8") = (u64)out; u64 top = (u64)work + WORK, entry = (u64)code;
    __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
        "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n" : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+a"(top), "+c"(entry) : : "r9", "r10", "r11", "cc", "memory");
    if (rdi != 0) { fprintf(stderr, "the program stopped, status %ld\n", (long)rdi); abort(); }
    assert(rsi <= OUT); return rsi;
}
static u64 l4(const u8 *p) { return p[0] | p[1] << 8 | p[2] << 16 | (u64)p[3] << 24; }
static void p4(u8 *p, u64 a) { for (int i = 0; i < 4; i++) p[i] = a >> 8 * i; }
static u8 *file(const char *name, u64 *n) { int f = open(name, O_RDONLY); struct stat s; assert(f >= 0 && fstat(f, &s) == 0); *n = s.st_size; u8 *p = *n ? mmap(0, *n, PROT_READ, MAP_PRIVATE, f, 0) : malloc(1); assert(p != MAP_FAILED); close(f); return p; }
// the names of a path as they stand on the disk, or `=` and 11 bytes in hex; how many, or 1000000 if one cannot be a name
static u64 split(char *path, u8 *to) {
    u64 names = 0;
    for (char *s = path, *e; s; s = e) {
        e = strchr(s, '/'); if (e) *e++ = 0; if (names == 255) return 1000000; u8 *a = to + 11 * names++; memset(a, 32, 11);
        if (*s == '=') { assert(strlen(s) == 23); for (int i = 0; i < 11; i++) assert(sscanf(s + 1 + 2 * i, "%2hhx", a + i) == 1); continue; }
        char *d = strchr(s, '.'); u64 l = d ? d - s : strlen(s), k = d ? strlen(d + 1) : 0; if (!l || l > 8 || k > 3) return 1000000;
        for (u64 i = 0; i < l + k; i++) { u8 b = i < l ? s[i] : d[1 + i - l]; a[i < l ? i : 8 + i - l] = b >= 'a' && b <= 'z' ? b - 32 : b; }
    }
    return names;
}
int main(int argc, char **argv) {
    static const char *why[] = {"ok", "damaged", "twice", "illegal", "full", "crowded", "tooLong"}, *ops[] = {"write", "append", "delete", "rename", "mkdir", "rmdir"}; static char line[70000], cmd[16], img[4096], path[60000], dat[60000], to[4096]; assert(argc == 2);
    code = map(0x80000000, IN); in = map(0x81000000, IN + 4096); out = map(0x82000000, OUT); work = map(0x100000000, WORK); u64 n, z, size; u8 *c = file(argv[1], &n); assert(n && n <= IN); memcpy(code, c, n);
    while (fgets(line, sizeof line, stdin)) {
        assert(sscanf(line, "%15s %4095s %59999s %59999s %4095s", cmd, img, path, dat, to) == 5); int timed = !strncmp(cmd, "time-", 5), op = 0; while (op < 6 && strcmp(cmd + 5 * timed, ops[op])) op++; assert(op < 6); u8 *D = file(img, &size), *C = op < 2 ? file(dat, &z) : (z = 0, malloc(1)); memset(in, 0, 256); u64 names = 0; int ok = 1;
        names = split(path, in + 256); ok = names <= 255;
        if (op == 3) {      // the new name goes behind the path; the directory must be the same
            static u8 to2[11 * 60000]; u64 k = split(dat, to2); ok = ok && k <= 255; int same = ok && k == names && !memcmp(to2, in + 256, 11 * (k - 1)); if (same) memcpy(in + 256 + 11 * names, to2 + 11 * (k - 1), 11); else ok = 0;
        }
        if (!ok) { puts("illegal"); fflush(stdout); munmap(D, size); if (z) munmap(C, z); else free(C); continue; }
        p4(in + 4, size / 512); p4(in + 8, z); p4(in + 12, names); p4(in + 188, op); n = 256 + 11 * names + (op == 3 ? 11 : 0); FILE *o = fopen(to, "wb"); assert(o); u64 rounds = 0, reads = 0, writes = 0, most = 0, longest = 0; const char *answer = 0; struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
        while (!answer) {
            assert(++rounds < 100000); if (n > most) most = n;
            u64 k = run(n), s = l4(out); if (k > longest) longest = k; assert(k >= 4 && 4 + s <= k && s <= IN); memcpy(in, out + 4, s); n = s; u8 *p = out + 4 + s, *e = out + k;
            while (p < e) {
                assert(!answer && p + 16 <= e); u64 a = l4(p), b = l4(p + 4), c2 = l4(p + 8), r = l4(p + 12); assert(r == 6 || c2 == 0); p += 16;
                if (r == 1) { assert(a < size / 512 && n + 512 <= IN); memcpy(in + n, D + 512 * a, 512); n += 512; reads++; }
                else if (r == 2 || r == 3 || r == 6) {
                    u8 x[517] = {1}; p4(x + 1, a); if (r == 2) { assert(p + 512 <= e); memcpy(x + 5, p, 512); p += 512; } else if (r == 6) { assert(b < size / 512 && c2 <= 512); memcpy(x + 5, D + 512 * b, c2); u64 q = 512 - c2; memcpy(x + 5 + c2, C, z < q ? z : q); } else { if (b < z) memcpy(x + 5, C + b, z - b < 512 ? z - b : 512); }
                    assert(s == 0 && fwrite(x, 1, 517, o) == 517); writes++;      // writes only when no round follows
                } else if (r == 4) assert(putc(0, o) == 0); else { assert(r == 5 && a < 7); answer = why[a]; }
            }
            assert(answer || n > s);      // a round that asks for nothing would go on for ever
        }
        assert(fclose(o) == 0); clock_gettime(CLOCK_MONOTONIC, &t1); munmap(D, size); if (z) munmap(C, z); else free(C);
        if (timed) printf("%s: %lu rounds, %lu sectors read, %lu written, input up to %lu, output up to %lu bytes, %.0f ms\n", answer, rounds, reads, writes, most, longest, (t1.tv_sec - t0.tv_sec) * 1e3 + (t1.tv_nsec - t0.tv_nsec) / 1e6); else puts(answer);
        fflush(stdout);
    }
}
