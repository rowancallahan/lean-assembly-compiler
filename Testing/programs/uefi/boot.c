/* boot: the tools of Testing/programs/cli without an operating system: a UEFI program with a small command line. UNPROVEN GLUE; each tool's code is what nano made.
   TOOL ARGS [< FILE] [| TOOL ARGS ..]; also: help, off, `same FILE` (after a |: is it this file, byte for byte?) and `try SOURCE ARGS`: nano, which is
   one of the tools here, compiles SOURCE and its translator makes x86-64 code of that; then it runs. A file is read from the disk this program was started from.
   nano's code wants its blocks between 2 and 3 GiB (as cli_x86.c). A machine may have no free memory there, or this program itself may lie there, so for each run the processor gets other page tables,
   in which that one gigabyte is memory taken from the firmware. The switch is done by a few instructions copied below 2 GiB, with interrupts off. The firmware's own tables are not written. */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long long u64;
#define E __attribute__((ms_abi))
typedef struct { u32 a; u16 b, c; u8 d[8]; } Guid;
typedef struct { u16 scan, ch; } Key;
typedef struct In { u64 reset; u64 (E *key)(struct In *, Key *); void *wait; } In;
typedef struct Out { u64 reset; u64 (E *str)(struct Out *, u16 *); u64 skip[4]; u64 (E *clear)(struct Out *); } Out;
typedef struct { u8 hdr[24]; u64 tpl[2]; u64 (E *pages)(u32, u32, u64, u64 *); u64 (E *freepages)(u64, u64); u64 map; u64 pool[2]; u64 ev[2]; u64 (E *wait)(u64, void **, u64 *); u64 sig[3];
  u64 proto[3]; u64 (E *handle)(void *, Guid *, void **); u64 rest[12]; u64 (E *watchdog)(u64, u64, u64, u16 *); } Boot;
typedef struct { u8 hdr[24]; u64 r[10]; void (E *reset)(u32, u64, u64, void *); } Run;
typedef struct { u8 hdr[24]; u16 *vendor; u32 rev; void *ih; In *in; void *oh; Out *out; void *eh; Out *err; Run *run; Boot *boot; } Sys;
typedef struct File { u64 rev; u64 (E *open)(struct File *, struct File **, u16 *, u64, u64); u64 (E *close)(struct File *); u64 del; u64 (E *read)(struct File *, u64 *, void *); } File;
typedef struct Vol { u64 rev; u64 (E *open)(struct Vol *, File **); } Vol;
typedef struct { u32 rev; void *parent; Sys *sys; void *dev; } Image;
static Sys *S; static void *me;
void *memcpy(void *d, const void *s, u64 n) { u8 *a = d; const u8 *b = s; while (n--) *a++ = *b++; return d; }
void *memset(void *d, int c, u64 n) { u8 *a = d; while (n--) *a++ = c; return d; }
static int same(const char *a, const char *b) { while (*a && *a == *b) a++, b++; return *a == *b; }
static void ch(u8 c) { u16 t[3] = {c, 0, 0}; if (c == 10) t[0] = 13, t[1] = 10; else if (c < 32 || c > 126) t[0] = '.'; S->out->str(S->out, t); }
static void say(const char *s) { while (*s) ch(*s++); }
static void num(u64 n) { if (n > 9) num(n / 10); ch(48 + n % 10); }
static void stop(const char *s) { say("STOP: "); say(s); ch(10); for (;;) __asm__("hlt"); }
#define MUST(c) do { if (!(c)) stop(#c); } while (0)

#include "tools.h" /* made by build.sh: blob_NAME, and Tool tools[] = {name, code, end, stdin, files (-1: all), status, empty, count, names} */

enum { MB = 1 << 20, IN = MB, OUT = 15 * MB };
static u64 piece = 1024;      /* MiB of real memory behind the window that starts at 0x80000000; 256 if there is not enough: too little for nano itself */
static u8 *mem; static u64 newcr3; static u8 *tramp;
#define CODEB (mem)
#define INB (mem + 16 * MB)
#define OUTB (mem + 32 * MB)
/* tramp(input length rcx) -> status rax, length in the second slot. Runs below 2 GiB; its two slots follow the code. */
extern u8 t0[], t1[];
__asm__(".text\nt0:\n push %rbx\n push %rbp\n push %rdi\n push %rsi\n push %r12\n push %r13\n push %r14\n push %r15\n pushfq\n cli\n mov %rsp, %rbx\n"
  " mov %cr3, %rax\n mov %rax, 2f(%rip)\n mov %rcx, %rsi\n mov %rdx, %cr3\n mov $0x81000000, %edi\n mov $0x88000000, %edx\n mov %r8, %rsp\n mov $0x82000000, %r8d\n mov $0xF00000, %r9d\n"      /* r9: OUT, the length of the output block */
  " lea 1f(%rip), %r15\n mov $0x80000000, %eax\n jmp *%rax\n1: mov 2f(%rip), %rax\n mov %rax, %cr3\n mov %rbx, %rsp\n mov %rsi, 3f(%rip)\n mov %rdi, %rax\n"
  " popfq\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rsi\n pop %rdi\n pop %rbp\n pop %rbx\n ret\n.balign 8\n2: .quad 0\n3: .quad 0\nt1:\n");
static u64 take(u64 pages, u64 below) { u64 a = below; MUST(S->boot->pages(1, 2, pages, &a) == 0); return a; }   /* AllocateMaxAddress, LoaderData */
static void setup(void) {
  u64 at = ~0ULL;
  u64 cr3, cr4; __asm__("mov %%cr3, %0\n mov %%cr4, %1" : "=r"(cr3), "=r"(cr4)); MUST(!(cr4 >> 12 & 1));   /* four levels of tables */
  u32 ra = 1, rb, rc, rd; __asm__("cpuid" : "+a"(ra), "=b"(rb), "=c"(rc), "=d"(rd)); MUST(rc >> 26 & rc >> 28 & 1);       /* nano divides with AVX instructions; firmware leaves them off */
  __asm__("mov %0, %%cr4\n xsetbv" : : "r"(cr4 | 1 << 18), "a"(7), "d"(0), "c"(0));
  if (S->boot->pages(1, 2, piece * 256 + 512, &at)) piece = 256, at = take(piece * 256 + 512, ~0ULL);
  mem = (u8 *)(at + 2 * MB - 1 & ~(u64)(2 * MB - 1));
  u64 *t = (u64 *)take(4, 0x7fffffff), A = 0x000ffffffffff000ULL, *l4 = (u64 *)(cr3 & A), *l3 = (u64 *)(l4[0] & A);
  MUST(l4[0] & 1);
  memcpy(t, l4, 4096); memcpy(t + 512, l3, 4096); memset(t + 1024, 0, 4096);
  t[0] = (u64)(t + 512) | 3; t[512 + 2] = (u64)(t + 1024) | 3;
  for (int i = 0; i < piece / 2; i++) t[1024 + i] = (u64)mem + i * 2ULL * MB | 0x83;      /* 2 MiB pages, writable; everything else in that gigabyte faults */
  newcr3 = (u64)t; tramp = (u8 *)(t + 1536); MUST(t1 - t0 < 4096); memcpy(tramp, t0, t1 - t0);
}
static int load(const char *name, u8 *to, u64 room, u64 *n) {   /* a file of the disk we came from */
  static Guid gi = {0x5B1B31A1, 0x9562, 0x11d2, {0x8E, 0x3F, 0, 0xA0, 0xC9, 0x69, 0x72, 0x3B}}, gv = {0x964e5b22, 0x6459, 0x11d2, {0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b}};
  Image *im; Vol *v; File *root, *f; u16 w[128]; int i = 0;
  for (; name[i] && i < 127; i++) w[i] = name[i] == '/' ? '\\' : (u8)name[i];
  w[i] = 0; *n = room;
  if (S->boot->handle(me, &gi, (void **)&im) || S->boot->handle(im->dev, &gv, (void **)&v) || v->open(v, &root) || root->open(root, &f, w, 1, 0)) return 0;
  int ok = f->read(f, n, to) == 0 && *n < room; f->close(f); root->close(root); return ok;
}
static u8 *last, *made; static u64 lastn;    /* output of the command before a `|` */
static int runtool(const Tool *t, int argc, char **argv, const char *from, int piped, int show) {   /* -> exit status, or -1 */
  static char *only[] = {"", "-"}; if (t->files < 0 && argc == 1) argc = 2, argv = only;   /* no file: stdin */
  int files = t->files < 0 ? argc - 1 : t->files, words = argc - 1 - (t->names ? 0 : files);
  if (argc - 1 < files) return say("missing file name\n"), -1;
  u64 n = 0, k;
  if (t->count) INB[n++] = words;
  for (int i = 1; i <= words; i++) { char *a = argv[i]; do INB[n++] = *a; while (*a++); }
  for (int i = argc - files; i < argc; i++) {
    if (same(argv[i], "-") && piped) { if (n + 4 + lastn > IN) return say("input over 1 MiB\n"), -1; memcpy(INB + n + 4, last, k = lastn); }
    else { const char *name = same(argv[i], "-") && from ? from : argv[i]; if (!load(name, INB + n + 4, IN + 1 - n - 4, &k)) return say(name), say(": cannot read, or over 1 MiB\n"), -1; }
    INB[n] = k >> 24; INB[n + 1] = k >> 16; INB[n + 2] = k >> 8; INB[n + 3] = k; n += 4 + k;
  }
  if (t->in) {
    if (from) { if (!load(from, INB + n, IN + 1 - n, &k)) return say(from), say(": cannot read, or over 1 MiB\n"), -1; n += k; }
    else if (piped) { if (n + lastn > IN) return say("input over 1 MiB\n"), -1; memcpy(INB + n, last, lastn); n += lastn; }
    else return say("this tool wants input: TOOL < FILE, or a | before it\n"), -1;
  }
  memcpy(CODEB, t->code, t->end - t->code);
  u64 st = ((u64 (E *)(u64, u64, u64))tramp)(n, newcr3, 0x80000000 + piece * MB), len = *(u64 *)(tramp + (t1 - t0) - 8);
  if (st > 1 || len > OUT || (t->status && !len)) return say("the code stopped, status "), num(-st), ch(10), -1;
  int rc = t->status ? OUTB[0] : len || !t->empty ? 0 : t->empty; u8 *o = OUTB + t->status; len -= t->status;
  if (show) for (u64 i = 0; i < len; i++) ch(o[i]);
  else { if (len > IN) return say("output over 1 MiB in a pipe\n"), -1; memcpy(last, o, len); lastn = len; }
  return rc;
}
static int has(const u8 *a, u64 n, const char *b) { for (u64 i = 0; i < n; i++) { u64 j = 0; while (b[j] && i + j < n && a[i + j] == (u8)b[j]) j++; if (!b[j]) return 1; } return 0; }
static const Tool *find(const char *n) { const Tool *t = tools; while (t->name && !same(t->name, n)) t++; return t; }
#ifdef MORE      /* ../drivers has more commands and says so in help; without it nothing changes here */
static int more(int argc, char **argv, const char *from, int piped, int show, int *status);
#endif
static int run(int argc, char **argv, const char *from, int piped, int show) {
  const Tool *t = find(argv[0]); u64 k;
#ifdef MORE
  int status; if (more(argc, argv, from, piped, show, &status)) return status;
#endif
  if (same(argv[0], "same") && argc == 2 && piped) {
    if (!load(argv[1], made, 2 * MB, &k)) return say(argv[1]), say(": cannot read\n"), -1;
    if (k != lastn) return say("no, "), num(lastn), say(" bytes, not "), num(k), ch(10), 1;
    for (u64 i = 0; i < k; i++) if (made[i] != last[i]) return say("no, from byte "), num(i), ch(10), 1;
    return say("the same, "), num(k), say(" bytes\n"), 0;
  }
  if (same(argv[0], "try") && argc >= 2) {
    char *a[] = {"nano"}, *b[] = {"tox86"}; static Tool mine;
    if (piped) return say("no | before try\n"), -1;
    if (runtool(find("nano"), 1, a, argv[1], 0, 0) < 0) return -1;
    if (!lastn) return say("nano refuses this program\n"), -1;
    if (!load(argv[1], made, MB, &k)) return -1;
    mine = (Tool){argv[1], made, 0, has(made, k, "\n-- stdin: yes"), has(made, k, "\n-- files: all") ? -1 : has(made, k, "\n-- files: 2") ? 2 : 0, has(made, k, "\n-- status: first"), has(made, k, "\n-- empty: 1"), has(made, k, "\n-- args: count"), has(made, k, "\n-- names: yes")};
    if (runtool(find("tox86"), 1, b, 0, 1, 0) < 0) return -1;
    memcpy(made, last, lastn); mine.end = made + lastn; return runtool(&mine, argc - 1, argv + 1, from, 0, show);
  }
  if (!t->name) return say(argv[0]), say(": no such tool; try help\n"), -1;
  return runtool(t, argc, argv, from, piped, show);
}
static void line(char *s) {   /* words, '..' and "..", one `< FILE` per command, `|` */
  static char b[512]; char *a[32], *from = 0, *w = b; int n = 0, piped = 0, rc = 0, want = 0;
  for (;;) {
    while (*s == ' ') s++;
    if (!*s || *s == '|') {
      if (!n) { if (*s || piped) say("empty command\n"); return; }
      rc = run(n, a, from, piped, !*s);
      if (rc) { say("[status "); if (rc < 0) say("-"); else num(rc); say("]\n"); }
      if (!*s || rc < 0) return;
      s++; n = 0; from = 0; piped = 1; w = b; continue;
    }
    if (*s == '<') { want = 1; s++; continue; }
    if (n == 31) return say("too many words\n");
    char *p = w;
    while (*s && *s != ' ' && *s != '|' && *s != '<') { if (*s == '\'' || *s == '"') { char q = *s++; while (*s && *s != q) *w++ = *s++; if (!*s) return say("open quote\n"); s++; } else *w++ = *s++; }
    *w++ = 0; if (want) from = p, want = 0; else a[n++] = p;
  }
}
u64 E efi_main(void *h, Sys *s) {
  S = s; me = h; S->boot->watchdog(0, 0, 0, 0); S->out->clear(S->out); setup(); last = (u8 *)take(257, ~0ULL); made = (u8 *)take(1024, ~0ULL);
  say("nanobox: no operating system. Tools compiled by nano, each with a proved theorem. Type help.\n");
  for (;;) {
    static char l[512]; int n = 0; say("# ");
    for (;;) {
      Key k; u64 which; S->boot->wait(1, &S->in->wait, &which);      /* the processor rests here */
      if (S->in->key(S->in, &k)) continue;
      if (k.ch == 13) break;
      if (k.ch == 8) { if (n) { n--; u16 e[4] = {8, 32, 8, 0}; S->out->str(S->out, e); } }
      else if (k.ch >= 32 && k.ch < 127 && n < 500) ch(l[n++] = k.ch);
    }
    l[n] = 0; ch(10);
    if (same(l, "help")) { say("tools:"); for (const Tool *t = tools; t->name; t++) ch(32), say(t->name); say("\nTOOL WORDS [< FILE] [| TOOL WORDS ..]   try SOURCE WORDS: compile and run   off: switch off\n");
#ifdef MORE
      say(MORE);
#endif
    }
    else if (same(l, "off")) S->run->reset(2, 0, 0, 0);
    else line(l);
  }
}
