/* SPDX-License-Identifier: GPL-2.0-only
   ../start/base.lean, the base as machine code, as a Linux program: firm DIR FILES COLS ROWS < KEYS, DIR/image from base.lean, which test/host.sh makes. Here stands a firmware made of C, with the functions that the base calls; what it calls "real" addresses is the same memory at another place.
   FILES: a directory, where a file is looked up instead of asking `path`; or disks, IMG+IMG,BYTES,FIRST,LAST+..: BYTES in a sector; the ones from FIRST to LAST cannot be read. The letters of the font in the image must be one pixel: c is one of brightness c. Writes the rows of cells that are shown each time a key is wanted. UNPROVEN test glue. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned u32; typedef unsigned long u64;
#define E __attribute__((ms_abi))
#define MUST(c) do { if (!(c)) fprintf(stderr, "STOP %s:%d %s\n", __FILE__, __LINE__, #c), exit(3); } while (0)
#define WINDOW ((u8 *)0x80000000UL)
#define REAL ((u8 *)0x7000000000UL)
#define W (WINDOW + (16 << 20))
enum { OUT = 2 << 20, CELLS = 0x1200000 };
static const char *files; static u32 size, width, height, red, step;
static u8 *screen; static struct { u64 rev; void *m, *reset, *read; FILE *f; u32 bytes, has, bad, last; struct { u32 id; u8 removable, present, part, readonly, cache; u32 size, align; u64 last; } media; } dev[4000]; static u32 ndev; static void *handles[4000];
static int ours(const void *p, u64 n) { return (u8 *)p >= REAL && (u8 *)p + n <= REAL + (1 << 30); }
/* the firmware; WHY=k: what the base must refuse, one thing for each of its sentences at a STOP */
static int why = -1;
static E u64 copymem(u8 *d, const u8 *s, u64 n) { MUST(ours(d, n) || d >= screen && d + n <= screen + step * height); memcpy(d, s, n); return 7; }
static E u64 watchdog(u64 a, u64 b, u64 c, void *d) { MUST(!a && !b && !c && !d); return 0; }
static const u8 blocks[16] = {0x21, 0x5b, 0x4e, 0x96, 0x59, 0x64, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b}, graphics[16] = {0xde, 0xa9, 0x42, 0x90, 0xdc, 0x23, 0x38, 0x4a, 0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a};
static E u64 locate(u32 how, const u8 *id, void *key, u64 *n, void ***h) { MUST(how == 2 && !memcmp(id, blocks, 16) && !key && ours(n, 8) && ours(h, 8)); *n = why == 1 ? 4001 : ndev; *h = handles; return why ? 0 : 0x800000000000000E; }
static E u64 handle(void *h, const u8 *id, void **b) { MUST(!memcmp(id, blocks, 16) && ours(b, 8)); u64 i = (u64)h - 1000; MUST(i < ndev); *b = &dev[i]; if (why == 2) return 0x8000000000000003;
  static u64 asked; static long gone = -1; if (!asked) { char *g = getenv("GONE"); if (g) gone = atol(g); }      /* GONE=k: the first disk is taken out after k questions behind the start; below 0, from the first one on another stands there, whose reads must not come */
  if (++asked > ndev && !i && getenv("GONE") && asked - ndev > (u64)labs(gone) - (gone < 0)) { if (gone >= 0) return 0x8000000000000002; *b = &dev[4000 - 1]; } return 0; }
static struct { u32 ver, w, h, format, mask[4], stride; } info; static struct { u32 max, mode; void *info; u64 infosize; u8 *fb; u64 size; } mode; static struct { void *fn[3]; void *mode; } gop;
static E u64 protocol(const u8 *id, void *reg, void **g) { MUST(!memcmp(id, graphics, 16) && !reg && ours(g, 8)); *g = &gop; return why == 3 ? 0x800000000000000E : 0; }
static E u64 readblocks(void *b, u32 id, u64 at, u64 n, u8 *to) {
  u64 d = ((u8 *)b - (u8 *)dev) / sizeof *dev; MUST(d < ndev && b == &dev[d] && id == dev[d].media.id && ours(to, n) && n <= 65536); u32 k = n / dev[d].bytes; MUST(n % dev[d].bytes == 0 && k && at < dev[d].has && k <= dev[d].has - at);
  memset(to, 0xEE, n); if (at <= dev[d].last && at + k > dev[d].bad) return 0x8000000000000007;      /* a failed read leaves rubbish */
  MUST(fseek(dev[d].f, (long)at * dev[d].bytes, SEEK_SET) == 0 && fread(to, 1, n, dev[d].f) == n); return 0;
}
static int event; static E u64 readkey(void *me, u16 *k); static E u64 text(void *me, const u16 *s);
static struct { void *reset, *read, *event; } input = {0, readkey, &event}; static struct { void *reset, *text; } output = {0, text};
static E u64 text(void *me, const u16 *s) { MUST(me == &output); fprintf(stderr, "the base says "); for (; *s; s++) fputc(*s, stderr); fprintf(stderr, "\n"); exit(3); }
static E u64 waitfor(u64 n, void **e, u64 *which) { MUST(n == 1 && ours(e, 8) && *e == &event && ours(which, 8)); *which = 0; return 0; }
static E u64 readkey(void *me, u16 *k) {
  MUST(me == &input && ours(k, 4)); u8 *cells = W + 0x1360000; MUST(fwrite(cells, 1, size, stdout) == size);
  for (u32 i = 0; i < size / 2; i++) { u8 c = cells[2 * i], l = cells[2 * i + 1], *q = screen + i / width * step + i % width * 4; u32 want = l == 1 ? c * 0x10101 : l == 2 ? (c * 90 / 255) << 16 | (c * 140 / 255) << 8 | c * 200 / 255 : 0; if (l < 3) MUST((red ? q[2] | q[1] << 8 | q[0] << 16 : q[0] | q[1] << 8 | q[2] << 16) == want); else MUST(q[0] | q[1] | q[2]); }      /* the screen shows these cells; coverage of the letter c is c */
  int c = getchar(); if (c == EOF) { MUST(fclose(stdout) == 0); exit(0); } k[0] = 99; k[1] = c; if (!c) { k[1] = 65; return 6; } return 0;      /* 0: no key after all */
}
/* from the base to C and back: the gate, and the program for a directory of files */
__attribute__((used, visibility("hidden"))) u64 long_ago, from; extern u8 gate[], instead[];
__asm__("gate: mov %r15, from(%rip)\n mov long_ago(%rip), %rsp\n sub $48, %rsp\n mov %r10, 32(%rsp)\n call *%rax\n mov $77, %rbx\n mov %rbx, %rcx\n mov %rbx, %rdx\n mov %rbx, %rsi\n mov %rbx, %rdi\n mov %rbx, %r8\n mov %rbx, %r9\n mov %rbx, %r10\n mov %rbx, %r11\n mov %rbx, %r12\n mov %rbx, %r13\n mov %rbx, %r14\n mov from(%rip), %r15\n mov %rbx, %rsp\n jmp *%r15\n"
        "instead: mov %r15, from(%rip)\n mov %rbx, %rbp\n mov %rsi, %rdi\n mov long_ago(%rip), %rsp\n call finds\n mov %rax, %rsi\n xor %edi, %edi\n mov %rbp, %rbx\n mov from(%rip), %r15\n jmp *%r15\n"
        "enter: push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n sub $264, %rsp\n mov %rsp, long_ago(%rip)\n mov (%rdi), %r12\n mov 8(%rdi), %rsi\n mov 16(%rdi), %r14\n mov 24(%rdi), %r13\n mov 32(%rdi), %rdi\n mov $0x80000000, %eax\n jmp *%rax\n"); void enter(u64 *);
long finds(u64 n) {      /* `path` for a directory of files: 0, nothing there, or 2 and the text */
  const u8 *p = W + 1; u8 *o = W + OUT; n--; char name[600]; snprintf(name, sizeof name, "%s/%.*s%s", files, (int)n, p, ((u64 *)(W + CELLS))[15] ? ".find" : n && p[n - 1] == '/' ? ".ls" : "");
  FILE *f = n && (p[0] != '/' || n == 1) && !memmem(p, n, "..", 2) && !memmem(p, n, "//", 2) ? fopen(name, "rb") : 0; o[0] = 0; if (!f) return 1;
  o[0] = 2; long k = fread(o + 1, 1, 1 << 20, f); if (ferror(f)) o[0] = 0, k = 0; fclose(f); return 1 + k;
}
static u64 load(const char *dir, const char *name, u8 *to, u64 most) { char f[600]; snprintf(f, sizeof f, "%s/%s", dir, name); FILE *h = fopen(f, "rb"); MUST(h); u64 n = fread(to, 1, most, h); MUST(n > 0 && n < most); fclose(h); return n; }
int main(int argc, char **argv) {
  MUST(argc == 5); files = argv[2];
  int m = memfd_create("window", 0); MUST(m >= 0 && ftruncate(m, 1 << 30) == 0); for (int i = 0; i < 2; i++) { u8 *at = i ? REAL : WINDOW; MUST(mmap(at, 1 << 30, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_SHARED | MAP_FIXED_NOREPLACE | MAP_NORESERVE, m, 0) == at); }
  memset(WINDOW, 0xA5, 64 << 20); load(argv[1], "image", WINDOW, 16 << 20);      /* the base may not take it for zeros */
  u64 *table = (u64 *)(WINDOW + 0x2000);
  u32 c = atoi(argv[3]), r = atoi(argv[4]); size = 2 * r * (c + 2); width = c + 2; height = r; red = r % 2; step = 4 * (width + r % 3); screen = malloc(step * height); memset(screen, 1, step * height);
  struct stat st; if (!stat(files, &st) && S_ISDIR(st.st_mode)) table[11] = (u64)instead;
  else for (char *f = strtok(argv[2], "+"); f; f = strtok(0, "+")) {
    u32 n = ndev++; MUST(n < 4000); dev[n].bytes = 512; dev[n].bad = 1; char *k = strchr(f, ','); if (k) { MUST(sscanf(k, ",%u,%u,%u", &dev[n].bytes, &dev[n].bad, &dev[n].last) == 3); *k = 0; }
    dev[n].f = fopen(f, "rb"); MUST(dev[n].f && fseek(dev[n].f, 0, SEEK_END) == 0); dev[n].has = ftell(dev[n].f) / dev[n].bytes; dev[n].m = &dev[n].media; dev[n].read = readblocks; dev[n].media.id = 0x80000001 + n; dev[n].media.present = 1; dev[n].media.size = dev[n].bytes; dev[n].media.align = n % 2; dev[n].media.last = dev[n].has - 1; handles[n] = (void *)(1000L + n);
  }
  if (getenv("WHY")) why = atoi(getenv("WHY"));
  info.w = width; info.h = height; info.format = !red; info.stride = step / 4; if (why == 4) info.h = 65537; if (why == 5) info.format = 2; mode.info = &info; mode.fb = screen; mode.size = step * height; gop.mode = &mode;
  static void *boot[50], *sys[13]; boot[12] = waitfor; boot[19] = handle; boot[32] = watchdog; boot[39] = locate; boot[40] = protocol; boot[44] = copymem; sys[6] = &input; sys[8] = &output;
  enter((u64[]){REAL - WINDOW, (u64)boot, (u64)gate, (u64)sys, (u64)copymem});
}
