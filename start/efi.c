/* SPDX-License-Identifier: GPL-2.0-only
   The program that the firmware of a PC (UEFI) starts, with nothing decided in C: base.h does what nano/drive.lean says. This will take the place of boot.c, and then become assembly that is proved.
   `t0`, `take`, `setup` and `run` are from nano's Testing/programs/uefi/boot.c, changed; see CREDITS.md. UNPROVEN GLUE.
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
enum { MB = 1 << 20, PIECE = 512, PLACE = 1 << 18 };      /* PIECE: MiB behind the window. PLACE: bytes for each program; they all lie ready at its beginning */
static u8 *mem, *tramp; static u64 newcr3;
#define W (mem + 16 * MB)
#include "base.h"
#include "programs.h"      /* made by build.sh: programs[17], a start and an end each, and font */

extern u8 t0[], t1[], back[];
/* nano's theorem wants the address to return to between 2 and 3 GiB, outside the program and its data, and a multiple of 4: there lies a jump to `back`. t0(length of the input, tables, top of the work memory, program, output) */
#define RETURN (mem + 112 * MB)
__asm__(".text\nt0:\n mov 0x28(%rsp), %rax\n push %rbx\n push %rbp\n push %rdi\n push %rsi\n push %r12\n push %r13\n push %r14\n push %r15\n pushfq\n cli\n mov %rsp, %rbx\n mov %rax, %r10\n"
  " mov %cr3, %rax\n mov %rax, 2f(%rip)\n mov %rcx, %rsi\n mov %rdx, %cr3\n mov $0x81000000, %edi\n mov $0x88000000, %edx\n mov %r8, %rsp\n mov %r10, %r8\n"
  " mov $0x87000000, %r15d\n jmp *%r9\nback: mov 2f(%rip), %rax\n mov %rax, %cr3\n mov %rbx, %rsp\n mov %rsi, 3f(%rip)\n mov %rdi, %rax\n"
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
  u64 to = (u64)tramp + (back - t0); MUST(to < 0x80000000ULL); RETURN[0] = 0xB8; *(u32 *)(RETURN + 1) = to; RETURN[5] = 0xFF; RETURN[6] = 0xE0;      /* mov $to, %eax; jmp *%rax */
  memset(W, 0, 34 * MB); for (int k = 0; k < PROGRAMS; k++) { MUST(programs[k].end - programs[k].code <= PLACE); memcpy(mem + k * PLACE, programs[k].code, programs[k].end - programs[k].code); }
}
static long long run(u32 k, u64 n) {
  u64 st = ((u64 (E *)(u64, u64, u64, u64, u64))tramp)(n, newcr3, 0x80000000ULL + (u64)PIECE * MB, 0x80000000ULL + k * PLACE, 0x81000000ULL + (k == DRIVE ? SIZE : OUT)), len = *(u64 *)(tramp + (t1 - t0) - 8);
  if (st == -1ull || st == -2ull) return -1;
  MUST((st == 0 || st == 1 && len == 0) && len <= (k == DRIVE ? 2 : 15) * MB); return len;      /* 1: nothing was written */
}

/* the devices that the firmware offers as a "block device", UEFI 2.10, 13.9 */
typedef struct { u32 id; u8 removable, present, part, readonly, cache; u32 size, align; u64 last; } Media;
typedef struct Block { u64 rev; Media *m; u64 reset; u64 (E *read)(struct Block *, u32, u64, u64, void *); } Block;
static struct { Block *b; u32 id; } dev[4000];      /* id: of the disk that was there at the start. If another is put in, the firmware refuses to read */
static u8 buf[65536] __attribute__((aligned(4096)));
static int fetch(u32 d, u32 at, u32 n) { MUST(d < 4000 && dev[d].b); if (dev[d].b->read(dev[d].b, dev[d].id, at, n, buf)) return 0; memcpy(W + SEC, buf, n); return 1; }
static void devices(void) {
  static Guid g = {0x964e5b21, 0x6459, 0x11d2, {0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b}}; u64 n; void **h; MUST(FN(312, u32, Guid *, void *, u64 *, void ***)(2, &g, 0, &n, &h) == 0);      /* LocateHandleBuffer */
  MUST(n <= 4000); u32 *info = (u32 *)(W + INFO); info[5] = n;
  for (u64 i = 0; i < n; i++) { Block *b; MUST(FN(152, void *, Guid *, void **)(h[i], &g, (void **)&b) == 0); dev[i].b = b; dev[i].id = b->m->id; u32 *d = info + 8 + 4 * i; d[0] = b->m->present; d[1] = b->m->align <= 4096 ? b->m->size : 0; *(u64 *)(d + 2) = b->m->last; }
}

/* the picture */
static u32 *fb, stride;
static void screen(void) {     /* the Graphics Output Protocol, UEFI 2.10, 12.9 */
  static Guid g = {0x9042a9de, 0x23dc, 0x4a38, {0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a}};
  struct { u64 fn[3]; struct { u32 max, mode; struct { u32 ver, w, h, format, mask[4], stride; } *info; u64 infosize, fb, size; } *mode; } *gop;
  MUST(FN(320, Guid *, void *, void **)(&g, 0, (void **)&gop) == 0); fb = (u32 *)gop->mode->fb; stride = gop->mode->info->stride;      /* LocateProtocol */
  u32 *info = (u32 *)(W + INFO); info[0] = gop->mode->info->w; info[1] = gop->mode->info->h; info[2] = stride; info[3] = gop->mode->info->format; info[4] = gop->mode->size < 0xffffffff ? gop->mode->size : 0xffffffff;
  memcpy(W + FONT, font, 2 + 95 * font[0] * font[1]);
}
static void lines(const u8 *p, u32 wide, u32 y, u32 n) { for (u32 i = 0; i < n; i++) memcpy(fb + (u64)(y + i) * stride, p + (u64)i * wide, wide); }
static u32 key(void) { Key k = {0}; u64 which; FN(96, u64, void **, u64 *)(1, &S->in->wait, &which); return S->in->key(S->in, &k) ? 0 : k.ch; }      /* WaitForEvent: the processor rests here */
u64 E efi_main(void *h, Sys *s) {
  S = s; FN(256, u64, u64, u64, u16 *)(0, 0, 0, 0);      /* no watchdog */
  setup(); devices(); screen(); base(); return 0;
}
