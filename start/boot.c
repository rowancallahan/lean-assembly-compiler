/* SPDX-License-Identifier: GPL-2.0-only
   The program that the firmware of a PC (UEFI) starts. Raw sectors, keys and the place of the picture come from the firmware; everything that decides something is a nano program: step (the command line), the tools, fat (finds a file), pixels (draws).
   `t0`, `take`, `setup` and `run` are from nano's Testing/programs/uefi/boot.c, `name83` and `file` from its drivers/drivers.c, both changed; see CREDITS.md. UNPROVEN GLUE.
   Nothing here can write to a disk: the only disk function that is called is ReadBlocks. */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long long u64;
#define E __attribute__((ms_abi))
typedef struct { u32 a; u16 b, c; u8 d[8]; } Guid;
typedef struct { u16 scan, ch; } Key;
typedef struct In { u64 reset; u64 (E *key)(struct In *, Key *); void *wait; } In;
typedef struct Out { u64 reset; u64 (E *str)(struct Out *, u16 *); } Out;
typedef struct { u8 hdr[24]; u16 *vendor; u32 rev; void *ih; In *in; void *oh; Out *out; void *eh; Out *err; void *run; u8 *boot; } Sys;
static Sys *S;
#define FN(off, ...) ((u64 (E *)(__VA_ARGS__))*(u64 *)(S->boot + off))      /* a boot service by its place in the table, UEFI 2.10, 4.4 */
void *memcpy(void *d, const void *s, u64 n) { void *r = d; __asm__ volatile("rep movsb" : "+D"(d), "+S"(s), "+c"(n) : : "memory"); return r; }
void *memset(void *d, int c, u64 n) { void *r = d; __asm__ volatile("rep stosb" : "+D"(d), "+c"(n) : "a"(c) : "memory"); return r; }
static void stop(const char *s) { for (const char *p = "STOP: "; *p; p++) { u16 t[2] = {*p}; S->out->str(S->out, t); } for (; *s; s++) { u16 t[2] = {*s}; S->out->str(S->out, t); } for (;;) __asm__("cli\n hlt"); }
#define MUST(c) do { if (!(c)) stop(#c); } while (0)
/* nano's code wants its memory between 2 and 3 GiB. There may be none, so for each run the processor gets other page tables, in which that gigabyte is memory from elsewhere. Interrupts are off meanwhile. */
enum { MB = 1 << 20, PIECE = 512 };      /* MiB behind the window */
static u8 *mem, *tramp; static u64 newcr3;
#define IN (mem + 16 * MB)
#define OUT (mem + 32 * MB)
#include "loop.h"
#include "programs.h"      /* made by build.sh: programs[9], a start and an end each, and font */

extern u8 t0[], t1[];
__asm__(".text\nt0:\n push %rbx\n push %rbp\n push %rdi\n push %rsi\n push %r12\n push %r13\n push %r14\n push %r15\n pushfq\n cli\n mov %rsp, %rbx\n"
  " mov %cr3, %rax\n mov %rax, 2f(%rip)\n mov %rcx, %rsi\n mov %rdx, %cr3\n mov $0x81000000, %edi\n mov $0x88000000, %edx\n mov %r8, %rsp\n mov $0x82000000, %r8d\n"
  " lea 1f(%rip), %r15\n mov $0x80000000, %eax\n jmp *%rax\n1: mov 2f(%rip), %rax\n mov %rax, %cr3\n mov %rbx, %rsp\n mov %rsi, 3f(%rip)\n mov %rdi, %rax\n"
  " popfq\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rsi\n pop %rdi\n pop %rbp\n pop %rbx\n ret\n.balign 8\n2: .quad 0\n3: .quad 0\nt1:\n");
static u64 take(u64 pages, u64 below) { u64 a = below; MUST(FN(40, u32, u32, u64, u64 *)(1, 2, pages, &a) == 0); return a; }   /* AllocatePages: anywhere below, LoaderData */
static void setup(void) {
  u64 cr3, cr4; __asm__("mov %%cr3, %0\n mov %%cr4, %1" : "=r"(cr3), "=r"(cr4)); MUST(!(cr4 >> 12 & 1));      /* four levels of tables */
  u32 ra = 1, rb, rc, rd; __asm__("cpuid" : "+a"(ra), "=b"(rb), "=c"(rc), "=d"(rd)); MUST(rc >> 26 & rc >> 28 & 1);       /* nano divides with AVX instructions; firmware leaves them off */
  __asm__("mov %0, %%cr4\n xsetbv" : : "r"(cr4 | 1 << 18), "a"(7), "d"(0), "c"(0));
  mem = (u8 *)(take(PIECE * 256 + 512, ~0ULL) + 2 * MB - 1 & ~(u64)(2 * MB - 1));
  u64 *t = (u64 *)take(4, 0x7fffffff), A = 0x000ffffffffff000ULL, *l4 = (u64 *)(cr3 & A), *l3 = (u64 *)(l4[0] & A); MUST(l4[0] & 1);
  memcpy(t, l4, 4096); memcpy(t + 512, l3, 4096); memset(t + 1024, 0, 4096); t[0] = (u64)(t + 512) | 3; t[512 + 2] = (u64)(t + 1024) | 3;
  for (int i = 0; i < PIECE / 2; i++) t[1024 + i] = (u64)mem + i * 2ULL * MB | 0x83;      /* 2 MiB pages; everything else in that gigabyte faults */
  newcr3 = (u64)t; tramp = (u8 *)(t + 1536); MUST(t1 - t0 < 4096); memcpy(tramp, t0, t1 - t0);
}
static u64 run(int k, u64 n) {      /* program k on the n bytes at IN -> the length of what it leaves at OUT */
  MUST(n <= MB); memcpy(mem, programs[k].code, programs[k].end - programs[k].code);
  u64 st = ((u64 (E *)(u64, u64, u64))tramp)(n, newcr3, 0x80000000ULL + (u64)PIECE * MB), len = *(u64 *)(tramp + (t1 - t0) - 8);
  MUST(st == 0 && len <= 15 * MB); return len;
}

/* the disks: every FAT32 volume that the firmware offers as a "block device", UEFI 2.10, 13.9 */
typedef struct { u32 id; u8 removable, present, part, readonly, cache; u32 size, align; u64 last; } Media;
typedef struct Block { u64 rev; Media *m; u64 reset; u64 (E *read)(struct Block *, u32, u64, u64, void *); } Block;
static struct { Block *b; u32 n; } vols[16]; static int nvols;
static u8 buf[128 * 512] __attribute__((aligned(4096)));
static u8 *sectors(int i, u32 at, u32 n) { MUST(n >= 1 && n <= 128 && at < vols[i].n && n <= vols[i].n - at); MUST(vols[i].b->read(vols[i].b, vols[i].b->m->id, at, n * 512, buf) == 0); return buf; }
static void disks(void) {
  static Guid g = {0x964e5b21, 0x6459, 0x11d2, {0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b}}; u64 n; void **h; MUST(FN(312, u32, Guid *, void *, u64 *, void ***)(2, &g, 0, &n, &h) == 0);      /* LocateHandleBuffer */
  for (u64 i = 0; i < n; i++) {
    Block *b; MUST(FN(152, void *, Guid *, void **)(h[i], &g, (void **)&b) == 0); if (!b->m->present || b->m->size != 512) continue;      /* disks with other sectors are left out */
    MUST(nvols < 16 && b->m->align <= 4096); vols[nvols].b = b; vols[nvols].n = b->m->last < 0xffffffff ? b->m->last + 1 : 0xffffffff; u8 *s = sectors(nvols, 0, 1);
    if (s[510] == 0x55 && s[511] == 0xAA && s[11] == 0 && s[12] == 2 && s[16] && !s[17] && !s[18] && !s[22] && !s[23]) nvols++;      /* no FAT32 (perhaps a partition table): left out */
  }
}
static int name83(const u8 *w, u32 k, u8 *q) {      /* "dir/a.txt" -> 2, "DIR        ", "A       TXT"; 0 if it is not such a name */
  int n = 0, i = 0, dot = 0; memset(q + 1, ' ', 11 * 16);
  for (const u8 *e = w + k;; w++) {
    if (w == e || *w == '/') { if (!i || ++n == 16) return 0; if (w == e) break; i = dot = 0; continue; }
    if (*w == '.') { if (dot || !i) return 0; dot = 1; i = 8; continue; }
    if (*w <= 32 || *w > 126 || i == (dot ? 11 : 8)) return 0;
    q[1 + 11 * n + i++] = *w >= 'a' && *w <= 'z' ? *w - 32 : *w;
  }
  return q[0] = n;
}
static long long file(const u8 *path, u32 k, u32 most, u8 *to) {      /* the first volume that has it. nano's fat says which sector it wants, until it has found the file */
  static u8 q[MB], ans[6 + 4 * 65536]; int names = name83(path, k, q); if (!names) return -1;
  for (int i = 0; i < nvols; i++) for (u64 n = 1 + 11 * names;;) {
    memcpy(IN, q, n); u64 len = run(FAT, n); if (OUT[0] == 0) break;
    if (OUT[0] == 1) { u32 s = big4(OUT + 1); MUST(len == 5 && n + 516 <= MB); memcpy(q + n, OUT + 1, 4); memcpy(q + n + 4, sectors(i, s, 1), 512); n += 516; continue; }
    MUST(OUT[0] == 2 && len <= sizeof ans); memcpy(ans, OUT, len); u32 size = big4(ans + 2), at = 0; if (size > most) return -2;
    for (u32 c = 6; c < len; c += 4) { u32 m = size - at < ans[1] * 512u ? size - at : ans[1] * 512; memcpy(to + at, sectors(i, big4(ans + c), ans[1]), m); at += m; }
    MUST(at == size); return size;
  }
  return -1;
}

/* the picture */
static struct { u32 *fb; u32 stride, w, h, cols, rows; int rgb; } scr;
static void screen(void) {     /* the Graphics Output Protocol, UEFI 2.10, 12.9 */
  static Guid g = {0x9042a9de, 0x23dc, 0x4a38, {0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a}};
  struct { u64 fn[3]; struct { u32 max, mode; struct { u32 ver, w, h, format, mask[4], stride; } *info; u64 infosize, fb, size; } *mode; } *gop;
  MUST(FN(320, Guid *, void *, void **)(&g, 0, (void **)&gop) == 0); MUST(gop->mode->info->format < 2);      /* LocateProtocol; 32 bits per pixel, red or blue first */
  scr.w = gop->mode->info->w; scr.h = gop->mode->info->h; scr.stride = gop->mode->info->stride; scr.fb = (u32 *)gop->mode->fb; scr.rgb = gop->mode->info->format == 0; MUST((u64)scr.stride * scr.h * 4 <= gop->mode->size);
  for (u64 i = 0; i < (u64)scr.stride * scr.h; i++) scr.fb[i] = 0;
  scr.cols = scr.w / font[0] - 2; if (scr.cols > 253) scr.cols = 253; scr.rows = scr.h / font[1]; if (scr.rows > 255) scr.rows = 255;
}
static void show(const u8 *p) {      /* p: rows of cells. Rows that are as they were are not drawn again */
  static u8 old[60000], new[60000]; static int drawn; u32 row = 2 * (scr.cols + 2), wide = (scr.cols + 2) * font[0], size = scr.rows * row, letters = 95 * font[0] * font[1], band = MB / (4 * wide * font[1]);      /* nano's lists hold 2 MiB */
  MUST(size <= sizeof new && band); memcpy(new, p, size);
  for (u32 a = 0, e; a < scr.rows; a = e) {
    #define SAME(r) ({ u32 i = 0; while (i < row && old[(r) * row + i] == new[(r) * row + i]) i++; drawn && i == row; })
    e = a + 1; if (SAME(a)) continue;
    while (e < scr.rows && e - a < band && !SAME(e)) e++;
    u32 y = a * font[1], n = (e - a) * font[1]; IN[0] = scr.cols + 2; IN[1] = font[0]; IN[2] = font[1]; IN[3] = y >> 8; IN[4] = y; IN[5] = n >> 8; IN[6] = n; memcpy(IN + 7, font + 2, letters); memcpy(IN + 7 + letters, new, size);
    MUST(run(PIXELS, 7 + letters + size) == 4ull * wide * n); u32 *q = (u32 *)OUT;
    for (u32 i = 0; i < n; i++) for (u32 x = 0; x < wide; x++, q++) scr.fb[(y + i) * scr.stride + x] = scr.rgb ? *q >> 16 & 255 | *q & 0xff00 | (*q & 255) << 16 : *q;
  }
  memcpy(old, new, size); drawn = 1;
}
static u8 key(void) {
  for (;;) { Key k; u64 which; FN(96, u64, void **, u64 *)(1, &S->in->wait, &which); if (S->in->key(S->in, &k) == 0 && k.ch < 256 && k.ch) return k.ch; }      /* WaitForEvent: the processor rests here */
}
u64 E efi_main(void *h, Sys *s) {
  S = s; FN(256, u64, u64, u64, u16 *)(0, 0, 0, 0);      /* no watchdog */
  setup(); disks(); screen(); loop(scr.cols, scr.rows); return 0;
}
