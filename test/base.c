/* SPDX-License-Identifier: GPL-2.0-only
   ../start/base.h as a Linux program: base CODEDIR FILES COLS ROWS < KEYS, like host.c, which does the same with ../start/loop.h. FILES: a directory, where a file is looked up instead of asking `path`; or disks, IMG+IMG,BYTES,FIRST,LAST+..: see host.c. The letters of its font are one pixel. Writes the rows of cells that are shown each time a key is wanted. UNPROVEN test glue. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
typedef unsigned char u8; typedef unsigned u32; typedef unsigned long u64;
#define MUST(c) do { if (!(c)) fprintf(stderr, "STOP %s:%d %s\n", __FILE__, __LINE__, #c), exit(3); } while (0)
#define PLACE(k) ((u8 *)0x80000000UL + 0x40000 * (k))      /* each program lies ready */
#define W ((u8 *)0x81000000UL)
#include "../start/base.h"
static const char *files; static u32 size, width, height, red;      /* red: the screen wants red first. Here every second height does */
static int plain; static u8 *drawn; static struct { FILE *f; u32 bytes, has, bad, last; } dev[4000];
static long long finds(u64 n) {      /* `path` for a directory of files: 0, nothing there, or 2 and the text */
  const u8 *p = W + 1; u8 *o = W + OUT; n--; char name[600]; snprintf(name, sizeof name, "%s/%.*s%s", files, (int)n, p, ((u64 *)(W + CELLS))[15] ? ".find" : n && p[n - 1] == '/' ? ".ls" : "");
  FILE *f = n && (p[0] != '/' || n == 1) && !memmem(p, n, "..", 2) && !memmem(p, n, "//", 2) ? fopen(name, "rb") : 0; o[0] = 0; if (!f) return 1;
  o[0] = 2; long k = fread(o + 1, 1, 1 << 20, f); if (ferror(f)) o[0] = 0, k = 0; fclose(f); return 1 + k;
}
static long long run(u32 k, u64 n) {
  if (plain && k == PATH) return finds(n);
  register long rdi __asm__("rdi") = (long)W, rsi __asm__("rsi") = n, rdx __asm__("rdx") = 0x88000000, r8 __asm__("r8") = (long)W + (k == DRIVE ? SIZE : OUT); long top = 0xC0000000, entry = (long)PLACE(k);
  __asm__ volatile("sub $128, %%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp, %%rbx\n mov %%rax, %%rsp\n lea 1f(%%rip), %%r15\n jmp *%%rcx\n"
    "1: mov %%rbx, %%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128, %%rsp\n" : "+r"(rdi), "+r"(rsi), "+r"(rdx), "+r"(r8), "+a"(top), "+c"(entry) : : "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "cc", "memory");
  long st = rdi, len = rsi; if (st == -1 || st == -2) return -1;
  MUST((st == 0 || st == 1 && len == 0) && len >= 0 && len <= (k == DRIVE ? 2 : 14) << 20); return len;
}
static int fetch(u32 d, u32 at, u32 n) {
  MUST(d < 4000 && dev[d].f); u32 k = n / dev[d].bytes; MUST(n % dev[d].bytes == 0 && k && at < dev[d].has && k <= dev[d].has - at);      /* nothing behind the end is asked for */
  if (at <= dev[d].last && at + k > dev[d].bad) return 0;
  MUST(fseek(dev[d].f, (long)at * dev[d].bytes, SEEK_SET) == 0 && fread(W + SEC, 1, n, dev[d].f) == n); return 1;
}
static void lines(const u8 *p, u32 wide, u32 y, u32 n) { MUST(wide <= 4 * width && y <= height && n <= height - y); for (u32 i = 0; i < n; i++) memcpy(drawn + (u64)(y + i) * 4 * width, p + i * wide, wide); }
static u32 key(void) {
  u8 *cells = W + 0x1360000; MUST(fwrite(cells, 1, size, stdout) == size);
  for (u32 i = 0; i < size / 2; i++) { u8 c = cells[2 * i], l = cells[2 * i + 1], *q = drawn + 4 * i; u32 want = l == 1 ? c * 0x10101 : l == 2 ? (c * 90 / 255) << 16 | (c * 140 / 255) << 8 | c * 200 / 255 : 0; if (l < 3) MUST((red ? q[2] | q[1] << 8 | q[0] << 16 : q[0] | q[1] << 8 | q[2] << 16) == want); else MUST(q[0] | q[1] | q[2]); }      /* the screen shows these cells; coverage of the letter c is c */
  int c = getchar(); if (c == EOF) { MUST(fclose(stdout) == 0); exit(0); } return c;
}
int main(int argc, char **argv) {
  static const char *names[] = {"step", "cat", "echo", "grep", "head", "sort", "wc", "tail", "fat", "pixels", "dir", "path", "list", "once", "tree", "drive", "swap"}; MUST(argc == 5); files = argv[2];
  MUST(mmap(PLACE(0), 0x40000000, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0) == PLACE(0));
  for (int i = 0; i < PROGRAMS; i++) { char f[600]; snprintf(f, sizeof f, "%s/%s.x86", argv[1], names[i]); FILE *h = fopen(f, "rb"); MUST(h); u64 n = fread(PLACE(i), 1, 0x40000, h); MUST(n > 0 && n < 0x40000); fclose(h); }
  u32 c = atoi(argv[3]), r = atoi(argv[4]), n = 0; size = 2 * r * (c + 2); width = c + 2; height = r; red = r % 2; drawn = malloc(4 * width * height); memset(drawn, 1, 4 * width * height);
  struct stat st; plain = !stat(files, &st) && S_ISDIR(st.st_mode);
  if (!plain) for (char *f = strtok(argv[2], "+"); f; f = strtok(0, "+"), n++) {
    MUST(n < 4000); dev[n].bytes = 512; dev[n].bad = 1; char *k = strchr(f, ','); if (k) { MUST(sscanf(k, ",%u,%u,%u", &dev[n].bytes, &dev[n].bad, &dev[n].last) == 3); *k = 0; }
    dev[n].f = fopen(f, "rb"); MUST(dev[n].f && fseek(dev[n].f, 0, SEEK_END) == 0); u64 last = ftell(dev[n].f) / dev[n].bytes - 1; dev[n].has = last + 1; u32 d[4] = {1, dev[n].bytes, last, last >> 32}; memcpy(W + INFO + 32 + 16 * n, d, 16);
  }
  u32 info[6] = {width, height, width, !red, 4 * width * height, n}; memcpy(W + INFO, info, 24); W[FONT] = W[FONT + 1] = 1; for (int i = 0; i < 95; i++) W[FONT + 2 + i] = 32 + i;
  base();
}
