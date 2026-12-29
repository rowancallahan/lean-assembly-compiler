/* SPDX-License-Identifier: GPL-2.0-only
   ../start/loop.h as a Linux program: host CODEDIR FILES COLS ROWS < KEYS. FILES: a directory, files are looked up as FILES/PATH, what `ls` reads as FILES/PATH/.ls, what `find` reads as FILES/PATH/.find; or pictures of FAT32 disks, a.img+b.img, read like the firmware does. Writes the rows of cells that are shown each time a key is wanted. UNPROVEN test glue. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
typedef unsigned char u8; typedef unsigned u32; typedef unsigned long u64;
#define MUST(c) do { if (!(c)) fprintf(stderr, "STOP %s:%d %s\n", __FILE__, __LINE__, #c), exit(3); } while (0)
#define CODE ((u8 *)0x80000000UL)
#define IN ((u8 *)0x81000000UL)
#define OUT ((u8 *)0x82000000UL)
#include "../start/loop.h"
static struct { u8 *p; long n; } prog[15]; static const char *files; static u32 size;
static long long run(int k, u64 n) {
  static int now = -1; if (k != now) memcpy(CODE, prog[k].p, prog[k].n), now = k; MUST(n <= 1 << 20);
  register long rdi __asm__("rdi") = (long)IN, rsi __asm__("rsi") = n, rdx __asm__("rdx") = 0x88000000, r8 __asm__("r8") = (long)OUT; long top = 0xC0000000, entry = (long)CODE;
  __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
    "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n" : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+a"(top), "+c"(entry) : : "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "cc", "memory");
  long st = rdi, out = rsi;
  if (st == -1 || st == -2) return -1;
  if (!(st == 0 || st == 1 && out == 0)) {      /* keep what is needed to look for the reason */
    char f[99]; snprintf(f, sizeof f, "/tmp/stop.%d.in", getpid()); FILE *h = fopen(f, "wb"); MUST(h && fwrite(IN, 1, n, h) == n && fclose(h) == 0);
    fprintf(stderr, "program %d, status %ld, output %ld, input %lu bytes in %s, code %s\n", k, st, out, n, f, memcmp(CODE, prog[k].p, prog[k].n) ? "CHANGED" : "as loaded");
  }
  MUST((st == 0 || st == 1 && out == 0) && out >= 0 && out <= 15 << 20); return out;
}
#define MB (1 << 20)
#include "../start/find.h"
/* A disk is a file, IMG, or IMG,BYTES,FIRST,LAST: its sectors are BYTES long, and the ones from FIRST to LAST cannot be read */
static struct { FILE *f; u32 has, bad, last; } img[9];
static u8 *sectors(int i, u32 at, u32 n) {
  static u8 b[128 * 512]; MUST(i < (int)nvols && n >= 1 && n <= 128); if (at >= img[i].has || n > img[i].has - at || (at <= img[i].last && at + n > img[i].bad)) return 0;
  MUST(fseek(img[i].f, at * 512L, SEEK_SET) == 0 && fread(b, 512, n, img[i].f) == n); return b;
}
static int disks;
static void disk(char *f) {
  disks = 1;
  u32 bytes = 512, bad = 1, last = 0; static u8 b[65536]; char *c = strchr(f, ','); if (c) { MUST(sscanf(c, ",%u,%u,%u", &bytes, &bad, &last) == 3); *c = 0; }
  FILE *h = fopen(f, "rb"); MUST(h && bytes <= sizeof b && fread(b, 1, bytes, h) == bytes && fseek(h, 0, SEEK_END) == 0); u32 has = ftell(h) / bytes;
  if (volume(bad != 0, bytes, has, b)) img[nvols - 1].f = h, img[nvols - 1].has = has, img[nvols - 1].bad = bad, img[nvols - 1].last = last;
}
static long long file(const u8 *path, u32 n, u32 most, u8 *to) {
  if (disks) return find(path, n, most, to);
  int all = n > 1 && path[n - 1] == '/' && path[n - 2] == '/'; n -= all;
  char name[600]; snprintf(name, sizeof name, "%s/%.*s%s", files, (int)n, path, all ? ".find" : n && path[n - 1] == '/' ? ".ls" : ""); FILE *f = n && (path[0] != '/' || n == 1) && !memmem(path, n, "..", 2) && !memmem(path, n, "//", 2) ? fopen(name, "rb") : 0; if (!f) return -1;
  long k = fread(to, 1, most + 1, f); if (ferror(f)) k = -1; fclose(f); return k > (long)most ? -2 : k;
}
static void show(const u8 *p) { MUST(fwrite(p, 1, size, stdout) == size); }
static u8 key(void) { int c = getchar(); if (c == EOF) { MUST(fclose(stdout) == 0); exit(0); } return c; }
int main(int argc, char **argv) {
  static const char *names[] = {"step", "cat", "echo", "grep", "head", "sort", "wc", "tail", "fat", "pixels", "dir", "path", "list", "once", "tree"}; MUST(argc == 5); files = argv[2];
  struct stat st; if (stat(files, &st) || S_ISREG(st.st_mode)) for (char *f = strtok(argv[2], "+"); f; f = strtok(0, "+")) disk(f);
  for (int i = 0; i < 15; i++) { char f[600]; snprintf(f, sizeof f, "%s/%s.x86", argv[1], names[i]); FILE *h = fopen(f, "rb"); MUST(h); prog[i].p = malloc(1 << 22); prog[i].n = fread(prog[i].p, 1, 1 << 22, h); fclose(h); }
  MUST(mmap(CODE, 0x40000000, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0) == CODE);
  u32 c = atoi(argv[3]), r = atoi(argv[4]); size = 2 * r * (c + 2); loop(c, r);
}
