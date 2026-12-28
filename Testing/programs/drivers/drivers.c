/* drivers: the command line of ../uefi/boot.c, which is included here unchanged, on devices of our own instead of the firmware's. UNPROVEN GLUE around the programs in nano/.
   boot.c asks a table `Sys` for everything. It gets one of ours, after ExitBootServices: the text goes to `put`, and nano/screen makes a picture of it, which is copied to the framebuffer;
   scan codes come from the keyboard controller, and nano/keys makes characters of them; sectors come from an AHCI or NVMe disk, and nano/fat finds the file in them. */
#define efi_main box_main
#define MORE "font small|medium|large: the size of the letters   box FILE WORDS [< FILE]: runs a program of the disk that nobody has proved, shut in\n"
#include "../uefi/boot.c"
#undef efi_main
#include "drv.h" /* made by image.sh: blob_screen, .. and blob_small, blob_medium, blob_large */
static Sys *fw;                                                      /* the firmware's own table */
#define BOOTFN(off, ...) ((u64 (E *)(__VA_ARGS__))*(u64 *)((u8 *)fw->boot + off))      /* a boot service by its place in the table, UEFI 2.10, 4.4 */
static void die(const char *s);
#undef MUST
#define MUST(c) do { if (!(c)) die(#c); } while (0)

static u8 inb(u16 p) { u8 r; __asm__ volatile("inb %w1, %b0" : "=a"(r) : "d"(p)); return r; }
static void outb(u16 p, u8 c) { __asm__ volatile("outb %b0, %w1" : : "a"(c), "d"(p)); }

/* scan codes wait here: the keyboard itself keeps only 16 */
#ifndef CODES
#define CODES 4096
#define SLOW 0      /* test.py: a machine that is too slow, with room for few codes */
#endif
static u8 codes[CODES], keystate; static u32 ncodes; static int keyson;
/* No room: everything that waits is forgotten, shift and control count as released, caps lock stays as it was. Only the place inside a key of several bytes is kept (1 after E0; 2, 3 inside the pause key E1 1D 45), or its rest would look like control. */
static void forget(void) {
  u8 a = codes[ncodes - 1], b = codes[ncodes - 2]; keystate = keystate & 16 | (b == 0xE1 ? 3 : a == 0xE1 ? 2 : a == 0xE0) << 6; ncodes = 0;
}
static void poll(void) { u8 st; while (keyson && (st = inb(0x64)) & 1) { u8 c = inb(0x60); if (!(st & 0x20)) { if (ncodes == CODES) forget(); codes[ncodes++] = c; } } }      /* 0x20: from the mouse */

/* the programs of nano/ run in a window of their own, so that they can run while a tool's output is still in boot.c's */
static struct { u8 *mem; u64 cr3; u8 *tramp; } win;
#define DIN (win.mem + 16 * MB)
#define DOUT (win.mem + 32 * MB)
static u64 nano(const u8 *code, const u8 *end, u64 n) {     /* input: n bytes at DIN; -> length of the output at DOUT */
  MUST(n <= IN); memcpy(win.mem, code, end - code);
  u64 st = ((u64 (E *)(u64, u64, u64))win.tramp)(n, win.cr3, 0x80000000 + 256 * MB), len = *(u64 *)(win.tramp + (t1 - t0) - 8);
  MUST(st == 0 && len <= OUT); return len;
}
#define NANO(name, n) nano(blob_##name, end_##name, n)

/* screen */
static struct { u32 *fb, *old; u32 stride, w, h, cols, rows; const u8 *font; } scr;      /* old: what is on the screen; the framebuffer itself is slow to read */
static const u8 colours[17][3] = {{205, 209, 217}, {255, 255, 255}, {126, 200, 145}, [16] = {24, 26, 31}};      /* red, green, blue: output, what is typed, the prompt; behind the letters */
static int rgb;                                                       /* the framebuffer has red first */
static u8 text[1 << 17], tint[1 << 17], colour, shown[1 << 17]; static u32 tn, sn, srows, fresh = 1;
static u32 row(u32 n) {      /* in which row is place n; only to draw less: nano/screen decides where a letter goes */
  u32 r = 0, l = 0; for (u32 i = 0; i < n; i++) if (text[i] == 10) r++, l = 0; else if (l == scr.cols) r++, l = 1; else l++;
  return r;
}
static void setfont(const u8 *f) {
  scr.font = f; scr.cols = scr.w / f[0] < 255 ? scr.w / f[0] : 255; scr.rows = scr.h / f[1] < 255 ? scr.h / f[1] : 255; MUST(scr.cols && scr.rows); srows = ~0u;
  const u8 *c = colours[16]; u32 back = rgb ? c[0] | c[1] << 8 | c[2] << 16 : c[2] | c[1] << 8 | c[0] << 16; for (u64 i = 0; i < (u64)scr.stride * scr.h; i++) scr.fb[i] = scr.old[i] = back;
}
static void render(void) {
  u32 cw = scr.font[0], ch = scr.font[1], size = 256 * cw * ch, k = 0; u8 *in = DIN; in[0] = scr.cols; in[1] = scr.rows; in[2] = cw; in[3] = ch;
  for (int i = 0; i < 17; i++) for (int j = 0; j < 3; j++) in[8 + 3 * i + j] = colours[i][rgb ? j : 2 - j];
  memcpy(in + 59, scr.font + 2, size); text[tn] = '_'; tint[tn] = 1; u8 *t = in + 59 + size; for (u32 i = 0; i <= tn; i++) t[2 * i] = text[i], t[2 * i + 1] = tint[i];
  /* what has not changed is not drawn again: the rows before the first letter that is new, if the text did not move */
  while (k < tn && k < sn && text[k] == shown[k]) k++;
  u32 r = row(tn + 1) + 1, a = row(k), e = r, top = r > scr.rows ? r - scr.rows : 0; if (srows != ~0u && (srows > scr.rows ? srows - scr.rows : 0) == top) e = srows > r ? srows : r; else a = top, e = top + scr.rows;
  memcpy(shown, text, tn); sn = tn; srows = r; a = a > top ? a - top : 0; e -= top; if (e > scr.rows) e = scr.rows;
  u32 wide = scr.cols * cw, band = (2 << 20) / (4 * wide); if (band > 8 * ch) band = 8 * ch;      /* nano's lists hold 2 MiB; and a look at the keyboard now and then */
  for (u32 y = a * ch, n; y < e * ch; y += n) {
    n = e * ch - y < band ? e * ch - y : band; in[4] = y >> 8; in[5] = y; in[6] = n >> 8; in[7] = n; MUST(NANO(screen, 59 + size + 2 * tn + 2) == 4 * wide * n); u32 *p = (u32 *)DOUT;
    for (u32 i = 0; i < n; i++) { poll(); u32 *f = scr.fb + (y + i) * scr.stride, *o = scr.old + (y + i) * scr.stride; for (u32 x = 0; x < wide; x++, p++) if (*p != o[x]) f[x] = o[x] = *p; }
  }
}
static void put(u8 c) {
  if (c == 13) return;
  if (c == 8) { MUST(tn && text[tn - 1] != 10); tn--; return; }
  if (tn == sizeof text - 1) { u32 k = tn / 2; while (k < tn && text[k - 1] != 10) k++; memcpy(text, text + k, tn - k); memcpy(tint, tint + k, tn - k); tn -= k; srows = ~0u; }      /* forget the older half, whole lines */
  text[tn] = c; tint[tn++] = colour;
  if (c == 10) { u32 k = tn - 1; while (k && text[k - 1] != 10) k--; if (has(text + k, 6, "STOP: ")) render(); }           /* boot.c says this and halts */
}
static int font(const char *n) { const u8 *f = same(n, "small") ? blob_small : same(n, "medium") ? blob_medium : same(n, "large") ? blob_large : 0; if (f) setfont(f); return !!f; }
static int box_run(int argc, char **argv, const char *from, int piped, int show);
static int more(int argc, char **argv, const char *from, int piped, int show, int *status) {
  if (same(argv[0], "font")) return *status = argc == 2 && !from && !piped && show && font(argv[1]) ? 0 : (say("font small, font medium or font large\n"), -1), 1;
  if (same(argv[0], "box")) return *status = box_run(argc, argv, from, piped, show), 1;
  return 0;
}
static void die(const char *s) {      /* no nano here: it may be what failed. White lines on the screen, and the text on the serial line */
  for (const char *p = "STOP: "; *p; p++) outb(0x3f8, *p);
  for (; *s; s++) outb(0x3f8, *s);
  if (scr.fb) for (u32 i = 0; i < scr.h; i += 8) for (u32 x = 0; x < scr.w; x++) scr.fb[i * scr.stride + x] = 0xffffff;
  for (;;) __asm__("cli\n hlt");
}
static u64 E d_str(Out *o, u16 *s) { while (*s) put(*s++); return 0; }
static u64 E d_clear(Out *o) { tn = 0; srows = ~0u; return 0; }
static void screen_start(void) {     /* the Graphics Output Protocol, UEFI 2.10, 12.9 */
  static Guid g = {0x9042a9de, 0x23dc, 0x4a38, {0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a}};
  struct { u64 fn[3]; struct { u32 max, mode; struct { u32 ver, w, h, format, mask[4], stride; } *info; u64 infosize, fb, size; } *mode; } *gop;
  MUST(BOOTFN(320, Guid *, void *, void **)(&g, 0, (void **)&gop) == 0); MUST(gop->mode->info->format < 2);      /* 32 bits per pixel, red or blue first */
  scr.w = gop->mode->info->w; scr.h = gop->mode->info->h; scr.stride = gop->mode->info->stride; scr.fb = (u32 *)gop->mode->fb;
  rgb = gop->mode->info->format == 0; MUST((u64)scr.stride * scr.h * 4 <= gop->mode->size && scr.h < 65536); scr.old = (u32 *)take(((u64)scr.stride * scr.h * 4 + 4095) / 4096, ~0ULL); setfont(scr.w >= 1600 ? blob_medium : blob_small);
}

/* keyboard: the i8042 controller by its ports, polled (IBM PS/2 Technical Reference, keyboard and auxiliary device controller) */
static void kwrite(u16 port, u8 c) { u32 k = 0; while (inb(0x64) & 2) MUST(++k < 1000000); outb(port, c); }
static u8 kread(void) { u32 k = 0; while (!(inb(0x64) & 1)) MUST(++k < 1000000); return inb(0x60); }
static void kflush(void) { u32 k = 0; while (inb(0x64) & 1) { inb(0x60); MUST(++k < 1000); } }
static u8 typed[CODES]; static u32 ntyped, attyped; static int dirty = 1;
static void keys_start(void) {
  kwrite(0x64, 0xAD); kwrite(0x64, 0xA7); kflush();                      /* keyboard and mouse off */
  kwrite(0x64, 0x20); u8 c = kread(); kwrite(0x64, 0x60); kwrite(0x60, c & ~0x13 | 0x40);      /* no interrupts, keyboard clock on, translate to set 1 */
  kwrite(0x64, 0xAE); kwrite(0x60, 0xF6); MUST(kread() == 0xFA); kwrite(0x60, 0xF4); MUST(kread() == 0xFA); keyson = 1;      /* the keyboard's defaults, then send */
}
static u64 E d_wait(u64 n, void **ev, u64 *which) {      /* until a character is typed; the picture is made when nothing waits */
  if (fresh && tn > 1) tint[tn - 1] = tint[tn - 2] = 2, fresh = 0;       /* the prompt, too */
  for (poll(); attyped == ntyped; poll()) {
    if (ncodes) {
      for (u32 i = 0; i < SLOW; i++) poll();
      DIN[0] = keystate; memcpy(DIN + 1, codes, ncodes); u64 k = NANO(keys, 1 + ncodes); MUST(k >= 1 && k <= 1 + ncodes); ncodes = 0;
      keystate = DOUT[k - 1]; memcpy(typed, DOUT, k - 1); ntyped = k - 1; attyped = 0;
    } else if (dirty) render(), dirty = 0;
    else __asm__("pause");
  }
  dirty = 1; *which = 0; return 0;
}
static u64 E d_key(In *in, Key *k) { MUST(attyped < ntyped); k->scan = 0; k->ch = typed[attyped++]; fresh = k->ch == 13; colour = !fresh; return 0; }      /* what is typed has a colour of its own */

/* disks: AHCI and NVMe controllers found on the PCI bus, polled, one command at a time. This file sends only commands that read: `ata` and `nvm` are the only places that start a command, and they check it */
#define R32(a) (*(volatile u32 *)(a))
#define R64(a) (*(volatile u64 *)(a))
#define UNTIL(c) do { u32 k = 0; while (!(c)) MUST(++k < 1u << 28); } while (0)
static u32 pci(u32 at, int off) { __asm__ volatile("outl %0, %w1" : : "a"(0x80000000 | at << 8 | off), "d"(0xcf8)); u32 r; __asm__ volatile("inl %w1, %0" : "=a"(r) : "d"(0xcfc)); return r; }
static void pciw(u32 at, int off, u32 x) { pci(at, off); __asm__ volatile("outl %0, %w1" : : "a"(x), "d"(0xcfc)); }
typedef struct Disk { u64 regs, sectors; int nvme; u32 bell; u8 *mem; } Disk;      /* mem: 5 pages. AHCI: command list, received FIS, command table; NVMe: admin queues, read queues; the last page is for the data */
static Disk disks[8]; static int ndisks; static u8 pages[8 * 5 * 4096] __attribute__((aligned(4096)));
#define DATA(d) ((d)->mem + 4 * 4096)
static void ata(Disk *d, u8 cmd, u64 lba, u32 n) {      /* AHCI 1.3.1, 4.2 and 5.5; the command as in ATA8-ACS: 0x25 READ DMA EXT, 0xEC IDENTIFY DEVICE */
  MUST(cmd == 0x25 || cmd == 0xEC); MUST(n >= 1 && n <= 8);
  u32 *h = (u32 *)d->mem; u8 *t = d->mem + 2 * 4096; memset(h, 0, 32); memset(t, 0, 0x90);
  h[0] = 5 | 1 << 16; *(u64 *)(h + 2) = (u64)t;                      /* 5 words of command, one piece of memory; bit 6, write, is 0 */
  t[0] = 0x27; t[1] = 0x80; t[2] = cmd; t[7] = 0x40; for (int i = 0; i < 3; i++) t[4 + i] = lba >> 8 * i, t[8 + i] = lba >> 24 + 8 * i;
  if (cmd == 0x25) t[12] = n;
  *(u64 *)(t + 0x80) = (u64)DATA(d); *(u32 *)(t + 0x8c) = n * 512 - 1;
  __asm__ volatile("mfence" : : : "memory"); UNTIL(!(R32(d->regs + 0x20) & 0x88)); R32(d->regs + 0x10) = ~0u; R32(d->regs + 0x38) = 1;
  UNTIL(!(R32(d->regs + 0x38) & 1) || R32(d->regs + 0x10) >> 30 & 1); MUST(!(R32(d->regs + 0x10) >> 30 & 1) && !(R32(d->regs + 0x20) & 1)); MUST(h[1] == n * 512);
}
static void ahci(u64 bar) {
  R32(bar + 4) |= 1u << 31; u32 ports = R32(bar + 12);
  for (int p = 0; p < 32; p++) {
    u64 r = bar + 0x100 + 0x80 * p; if (!(ports >> p & 1) || (R32(r + 0x28) & 15) != 3 || R32(r + 0x24) != 0x101) continue;      /* a disk is there */
    MUST(ndisks < 8); Disk *d = disks + ndisks; *d = (Disk){r, 0, 0, 0, pages + ndisks * 5 * 4096};
    R32(r + 0x18) &= ~1u; UNTIL(!(R32(r + 0x18) >> 15 & 1)); R32(r + 0x18) &= ~0x10u; UNTIL(!(R32(r + 0x18) >> 14 & 1));
    R32(r) = (u64)d->mem; R32(r + 4) = (u64)d->mem >> 32; R32(r + 8) = (u64)d->mem + 4096; R32(r + 12) = (u64)d->mem + 4096 >> 32; R32(r + 0x14) = 0; R32(r + 0x30) = ~0u;
    R32(r + 0x18) |= 0x10; UNTIL(!(R32(r + 0x20) & 0x88)); R32(r + 0x18) |= 1;
    ata(d, 0xEC, 0, 1); u16 *w = (u16 *)DATA(d); MUST(w[83] >> 10 & 1); d->sectors = *(u64 *)(w + 100);
    if ((w[106] & 0xd000) != 0x5000) ndisks++;                       /* sectors of 512 bytes; other disks are left out */
  }
}
static void nvm(Disk *d, int q, u8 op, u32 ns, u64 where, u64 c10, u32 c12) {      /* queue 0 or 1. NVM Express 1.4, 4.2 and 4.6. Queue 0: 6 Identify, 5 and 1 make our two queues in memory; queue 1: 2 Read */
  static u32 at[8][2]; MUST(q ? op == 2 : op == 6 || op == 5 || op == 1);
  u32 *tail = &at[d - disks][q], i = *tail % 16, *s = (u32 *)(d->mem + q * 8192) + i * 16; volatile u32 *c = (u32 *)(d->mem + q * 8192 + 4096) + i * 4;
  memset(s, 0, 64); s[0] = op | i << 16; s[1] = ns; *(u64 *)(s + 6) = where; *(u64 *)(s + 10) = c10; s[12] = c12;
  __asm__ volatile("mfence" : : : "memory"); R32(d->regs + 0x1000 + 2 * q * d->bell) = (i + 1) % 16;
  UNTIL((c[3] >> 16 & 1) != (*tail / 16 & 1)); MUST(c[3] >> 17 == 0 && (c[3] & 0xffff) == i); ++*tail; R32(d->regs + 0x1000 + (2 * q + 1) * d->bell) = *tail % 16;
}
static void nvme(u64 bar) {
  MUST(ndisks < 8); Disk *d = disks + ndisks; *d = (Disk){bar, 0, 1, 4u << (R64(bar) >> 32 & 15), pages + ndisks * 5 * 4096}; memset(d->mem, 0, 5 * 4096); MUST((R64(bar) >> 48 & 15) == 0);      /* pages of 4 KiB */
  R32(bar + 0x14) = 0; UNTIL(!(R32(bar + 0x1c) & 1)); R32(bar + 0xc) = ~0u; R32(bar + 0x24) = 15 << 16 | 15; R64(bar + 0x28) = (u64)d->mem; R64(bar + 0x30) = (u64)d->mem + 4096;
  R32(bar + 0x14) = 4 << 20 | 6 << 16 | 1; UNTIL(R32(bar + 0x1c) & 3); MUST(!(R32(bar + 0x1c) & 2));
  nvm(d, 0, 5, 0, (u64)d->mem + 12288, 1ULL << 32 | 15 << 16 | 1, 0); nvm(d, 0, 1, 0, (u64)d->mem + 8192, 0x10001ULL << 32 | 15 << 16 | 1, 0);
  nvm(d, 0, 6, 1, (u64)DATA(d), 0, 0); u8 *n = DATA(d); d->sectors = *(u64 *)n; if (n[128 + 4 * (n[26] & 15) + 2] == 9) ndisks++;      /* the first namespace, if its sectors have 512 bytes */
}
static u8 *sectors(Disk *d, u64 lba, u32 n) {     /* 1 to 8 */
  MUST(n >= 1 && n <= 8 && lba < d->sectors && n <= d->sectors - lba); if (d->nvme) nvm(d, 1, 2, 1, (u64)DATA(d), lba, n - 1); else ata(d, 0x25, lba, n); return DATA(d);
}
static struct { Disk *d; u64 start, n; } vols[32]; static int nvols;
static void vol(Disk *d, u64 start, u64 n) { MUST(nvols < 32 && start < d->sectors && n <= d->sectors - start); if (n) vols[nvols].d = d, vols[nvols].start = start, vols[nvols++].n = n; }
static void disks_start(void) {      /* every place where a FAT32 volume can begin: a whole disk, a partition of an old table (MBR) or of a new one (GPT: UEFI 2.10, 5.3) */
  for (u32 at = 0; at < 65536; at++) {
    if ((pci(at, 0) & 0xffff) == 0xffff || (at & 7 && !(pci(at & ~7u, 12) >> 23 & 1))) continue;      /* no such function */
    u32 c = pci(at, 8) >> 8; if (c != 0x010601 && c != 0x010802) continue;
    int o = c == 0x010601 ? 0x24 : 0x10; u64 bar = pci(at, o) & ~15u; if ((pci(at, o) & 6) == 4) bar |= (u64)pci(at, o + 4) << 32;
    MUST(bar); pciw(at, 4, pci(at, 4) & 0xffff | 0x406); if (o == 0x24) ahci(bar); else nvme(bar);      /* memory and bus master on, interrupt off */
  }
  for (Disk *d = disks; d < disks + ndisks; d++) {
    static u8 b[512]; memcpy(b, sectors(d, 0, 1), 512); if (b[510] != 0x55 || b[511] != 0xAA) continue;
    if (b[11] == 0 && b[12] == 2 && b[16]) { vol(d, 0, d->sectors); continue; }
    for (int i = 0; i < 4; i++) {
      u8 *e = b + 446 + 16 * i; u32 s = *(u32 *)(e + 8), n = *(u32 *)(e + 12);
      if (e[4] == 0x0B || e[4] == 0x0C || e[4] == 0xEF) vol(d, s, n);
      if (e[4] != 0xEE) continue;
      u8 *h = sectors(d, 1, 1); MUST(*(u64 *)h == 0x5452415020494645ULL && *(u32 *)(h + 84) == 128); u64 t = *(u64 *)(h + 72); u32 k = *(u32 *)(h + 80); MUST(k <= 1024);
      for (u32 j = 0; j < k; j++) { u64 *g = (u64 *)(sectors(d, t + j / 4, 1) + j % 4 * 128); static Guid efi = {0xC12A7328, 0xF81F, 0x11D2, {0xBA, 0x4B, 0, 0xA0, 0xC9, 0x3E, 0xC9, 0x3B}}, data = {0xEBD0A0A2, 0xB9E5, 0x4433, {0x87, 0xC0, 0x68, 0xB6, 0xB7, 0x26, 0x99, 0xC7}};
        if ((g[0] == *(u64 *)&efi && g[1] == *((u64 *)&efi + 1)) || (g[0] == *(u64 *)&data && g[1] == *((u64 *)&data + 1))) vol(d, g[4], g[5] - g[4] + 1); }
    }
  }
}

/* files: nano/fat says which sector it wants, until it has found the file */
static u8 ans[6 + 4 * 65536]; static u32 clusters; static int where;
static u32 big(const u8 *p) { return (u32)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
static int name83(const u16 *w, u8 *q) {      /* "dir\\a.txt" -> 2, "DIR        ", "A       TXT"; 0 if it is not such a name */
  int n = 0, i = 0, dot = 0; memset(q + 1, ' ', 11 * 16);
  for (;; w++) {
    if (*w == 0 || *w == '\\') { if (!i || ++n == 16) return 0; if (!*w) break; i = dot = 0; continue; }
    if (*w == '.') { if (dot || !i) return 0; dot = 1; i = 8; continue; }
    if (*w <= 32 || *w > 126 || i == (dot ? 11 : 8)) return 0;
    q[1 + 11 * n + i++] = *w >= 'a' && *w <= 'z' ? *w - 32 : *w;
  }
  return q[0] = n;
}
static int find_file(const u16 *w) {
  for (where = 0; where < nvols; where++) {
    int k = name83(w, DIN); if (!k) return 0;
    for (u64 n = 1 + 11 * k;;) {
      u64 len = NANO(fat, n); u8 *o = DOUT; if (o[0] == 0) break;
      if (o[0] == 2) { MUST(len <= sizeof ans); memcpy(ans, o, len); clusters = (len - 6) / 4; return 1; }
      u32 s = big(o + 1); MUST(o[0] == 1 && len == 5 && s < vols[where].n && n + 516 <= IN); memcpy(DIN + n, o + 1, 4); memcpy(DIN + n + 4, sectors(vols[where].d, vols[where].start + s, 1), 512); n += 516;
    }
  }
  return 0;
}
static u64 E f_close(File *f) { return 0; }
static u64 E f_read(File *f, u64 *n, void *to) {      /* the clusters one after another, up to the size */
  u64 size = big(ans + 2), at = 0; if (size < *n) *n = size;
  for (u32 i = 0; i < clusters && at < *n; i++) for (u32 j = 0; j < ans[1] && at < *n; j += 8) {
    u32 k = ans[1] - j < 8 ? ans[1] - j : 8, s = big(ans + 6 + 4 * i) + j; MUST(s < vols[where].n && k <= vols[where].n - s);
    u8 *b = sectors(vols[where].d, vols[where].start + s, k); u64 m = *n - at < k * 512 ? *n - at : k * 512; memcpy((u8 *)to + at, b, m); at += m;
  }
  MUST(at == *n); return 0;
}
static u64 E f_open(File *r, File **f, u16 *w, u64 mode, u64 attr);
static File root = {0, f_open, f_close}, afile = {0, 0, f_close, 0, f_read};
static u64 E f_open(File *r, File **f, u16 *w, u64 mode, u64 attr) { MUST(mode == 1); *f = &afile; return find_file(w) ? 0 : 14; }
static u64 E v_open(Vol *v, File **f) { *f = &root; return 0; }
static u64 E d_handle(void *h, Guid *g, void **p) {
  static Vol v = {0, v_open}; static Image im; MUST(g->a == 0x5B1B31A1 || g->a == 0x964e5b22);
  *p = g->a == 0x5B1B31A1 ? (void *)&im : (void *)&v; return 0;
}

/* what boot.c asks for after the firmware has gone */
static u64 pool, poolpages, low, lowpages = 4;
static u64 E d_pages(u32 how, u32 type, u64 n, u64 *a) {
  u64 *p = *a == 0x7fffffff ? &low : &pool, *left = *a == 0x7fffffff ? &lowpages : &poolpages;
  if (n > *left) return 9;
  *a = *p; *p += n * 4096; *left -= n; return 0;
}
static u64 E d_watchdog(u64 a, u64 b, u64 c, u16 *d) { return 0; }
static u8 map[1 << 16]; static u64 mapsize, mapeach;
static void goodbye(void *h) {       /* ExitBootServices, UEFI 2.10, 7.4: from here on no firmware, except to switch off */
  u64 size, key, each, r; u32 ver; int k = 0;
  do { size = sizeof map; MUST(BOOTFN(56, u64 *, void *, u64 *, u64 *, u32 *)(&size, map, &key, &each, &ver) == 0); } while ((r = BOOTFN(232, void *, u64)(h, key)) && ++k < 3);      /* the first call may change the map */
  MUST(r == 0); __asm__("cli"); mapsize = size; mapeach = each;
}
/* nano/mem: which pages are free. Nothing uses the list yet, how to give out memory is not decided; it goes to the serial line with the firmware's own map, and test.py compares */
static void hex(const char *s, const u8 *p, u64 n) { while (*s) outb(0x3f8, *s++); for (u64 i = 0; i < n; i++) outb(0x3f8, "0123456789abcdef"[p[i] >> 4]), outb(0x3f8, "0123456789abcdef"[p[i] & 15]); outb(0x3f8, 10); }
static void memory(void) {
  MUST(mapeach < 65536 && mapsize <= sizeof map); DIN[0] = mapeach; DIN[1] = mapeach >> 8; memcpy(DIN + 2, map, mapsize); hex("MAP ", DIN, 2 + mapsize);
  u64 n = NANO(mem, 2 + mapsize); MUST(n && n % 16 == 0); hex("FREE ", DOUT, n);
}
#include "box.c"
u64 E efi_main(void *h, Sys *s) {
  static Sys my; static Boot boot; static Out out; static In in;
  fw = S = s; piece = 256; setup(); win.mem = mem; win.cr3 = newcr3; win.tramp = tramp; piece = 1024;
  box_memory(); low = take(lowpages, 0x7fffffff); pool = ~0ULL; poolpages = 1024 * 256 + 512 + 257 + 1024;      /* what boot.c takes, with 1 GiB for nano; or with 256 MiB */
  if (fw->boot->pages(1, 2, poolpages, &pool)) poolpages -= 768 * 256, pool = take(poolpages, ~0ULL);
  screen_start(); goodbye(h); memory(); box_start(); keys_start(); disks_start();
  boot.pages = d_pages; boot.wait = d_wait; boot.handle = d_handle; boot.watchdog = d_watchdog; out.str = d_str; out.clear = d_clear; in.key = d_key;
  my.in = &in; my.out = &out; my.boot = &boot; my.run = s->run; return box_main(h, &my);
}
