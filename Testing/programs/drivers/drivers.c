/* drivers: the command line of ../uefi/boot.c, which is included here unchanged, on devices of our own instead of the firmware's. UNPROVEN GLUE around the programs in nano/.
   boot.c asks a table `Sys` for everything. It gets one of ours, after ExitBootServices: the text goes to `put`, and nano/screen makes a picture of it, which is copied to the framebuffer;
   scan codes come from the keyboard controller, and nano/keys makes characters of them. */
#define efi_main box_main
#include "../uefi/boot.c"
#undef efi_main
#include "drv.h" /* made by image.sh: blob_screen, .. and blob_font */
static Sys *fw;                                                      /* the firmware's own table */
#define BOOTFN(off, ...) ((u64 (E *)(__VA_ARGS__))*(u64 *)((u8 *)fw->boot + off))      /* a boot service by its place in the table, UEFI 2.10, 4.4 */
static void die(const char *s);
#undef MUST
#define MUST(c) do { if (!(c)) die(#c); } while (0)

static u8 inb(u16 p) { u8 r; __asm__ volatile("inb %w1, %b0" : "=a"(r) : "d"(p)); return r; }
static void outb(u16 p, u8 c) { __asm__ volatile("outb %b0, %w1" : : "a"(c), "d"(p)); }

/* scan codes wait here: the keyboard itself keeps only 16 */
static u8 ring[256]; static u8 ringin, ringout; static int keyson;
static void poll(void) { u8 st; while (keyson && (st = inb(0x64)) & 1) { u8 c = inb(0x60); if (!(st & 0x20)) { ring[ringin++] = c; MUST(ringin != ringout); } } }      /* 0x20: from the mouse */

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
static struct { u32 *fb; u32 stride, w, h, cols, rows; } scr;
static u8 text[1 << 17], old[255 * 255 * 16]; static u32 tn;
static void render(void) {
  u8 *in = DIN; in[0] = scr.cols; in[1] = scr.rows; memcpy(in + 2, blob_font, 4096); memcpy(in + 4098, text, tn); in[4098 + tn] = '_';
  u64 n = NANO(screen, 4099 + tn); MUST(n == scr.cols * scr.rows * 16);
  for (u32 i = 0; i < n; i++) {
    if (i % scr.cols == 0) poll();
    if (DOUT[i] == old[i]) continue;
    u32 *p = scr.fb + i / scr.cols * scr.stride + i % scr.cols * 8; old[i] = DOUT[i];
    for (int k = 0; k < 8; k++) p[k] = DOUT[i] >> (7 - k) & 1 ? 0xffffff : 0;
  }
}
static void put(u8 c) {
  if (c == 13) return;
  if (c == 8) { MUST(tn && text[tn - 1] != 10); tn--; return; }
  if (tn == sizeof text) { u32 k = tn / 2; while (k < tn && text[k - 1] != 10) k++; memcpy(text, text + k, tn -= k); }      /* forget the older half, whole lines */
  text[tn++] = c;
  if (c == 10) { u32 k = tn - 1; while (k && text[k - 1] != 10) k--; if (has(text + k, 6, "STOP: ")) render(); }           /* boot.c says this and halts */
}
static void die(const char *s) {      /* no nano here: it may be what failed. White lines on the screen, and the text on the serial line */
  for (const char *p = "STOP: "; *p; p++) outb(0x3f8, *p);
  for (; *s; s++) outb(0x3f8, *s);
  if (scr.fb) for (u32 i = 0; i < scr.h; i += 8) for (u32 x = 0; x < scr.w; x++) scr.fb[i * scr.stride + x] = 0xffffff;
  for (;;) __asm__("cli\n hlt");
}
static u64 E d_str(Out *o, u16 *s) { while (*s) put(*s++); return 0; }
static u64 E d_clear(Out *o) { tn = 0; return 0; }
static void screen_start(void) {     /* the Graphics Output Protocol, UEFI 2.10, 12.9 */
  static Guid g = {0x9042a9de, 0x23dc, 0x4a38, {0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a}};
  struct { u64 fn[3]; struct { u32 max, mode; struct { u32 ver, w, h, format, mask[4], stride; } *info; u64 infosize, fb, size; } *mode; } *gop;
  MUST(BOOTFN(320, Guid *, void *, void **)(&g, 0, (void **)&gop) == 0); MUST(gop->mode->info->format < 2);      /* 32 bits per pixel, red or blue first: the same for black and white */
  scr.w = gop->mode->info->w; scr.h = gop->mode->info->h; scr.stride = gop->mode->info->stride; scr.fb = (u32 *)gop->mode->fb;
  scr.cols = scr.w / 8 < 255 ? scr.w / 8 : 255; scr.rows = scr.h / 16 < 255 ? scr.h / 16 : 255;
  MUST(scr.cols && scr.rows && (u64)scr.stride * scr.h * 4 <= gop->mode->size);
  for (u64 i = 0; i < (u64)scr.stride * scr.h; i++) scr.fb[i] = 0;
}

/* keyboard: the i8042 controller by its ports, polled (IBM PS/2 Technical Reference, keyboard and auxiliary device controller) */
static void kwrite(u16 port, u8 c) { u32 k = 0; while (inb(0x64) & 2) MUST(++k < 1000000); outb(port, c); }
static u8 kread(void) { u32 k = 0; while (!(inb(0x64) & 1)) MUST(++k < 1000000); return inb(0x60); }
static void kflush(void) { u32 k = 0; while (inb(0x64) & 1) { inb(0x60); MUST(++k < 1000); } }
static u8 keystate, typed; static int dirty = 1;
static void keys_start(void) {
  kwrite(0x64, 0xAD); kwrite(0x64, 0xA7); kflush();                      /* keyboard and mouse off */
  kwrite(0x64, 0x20); u8 c = kread(); kwrite(0x64, 0x60); kwrite(0x60, c & ~0x13 | 0x40);      /* no interrupts, keyboard clock on, translate to set 1 */
  kwrite(0x64, 0xAE); kwrite(0x60, 0xF6); MUST(kread() == 0xFA); kwrite(0x60, 0xF4); MUST(kread() == 0xFA); keyson = 1;      /* the keyboard's defaults, then send */
}
static u64 E d_wait(u64 n, void **ev, u64 *which) {      /* until a character is typed; the picture is made when nothing waits */
  while (!typed) {
    poll();
    if (ringin != ringout) {
      DIN[0] = keystate; DIN[1] = ring[ringout++]; u64 n = NANO(keys, 2); MUST(n == 1 || n == 2);
      keystate = DOUT[n - 1]; if (n == 2) typed = DOUT[0];
    } else if (dirty) render(), dirty = 0;
    else __asm__("pause");
  }
  dirty = 1; *which = 0; return 0;
}
static u64 E d_key(In *in, Key *k) { MUST(typed); k->scan = 0; k->ch = typed; typed = 0; return 0; }

/* what boot.c asks for after the firmware has gone */
static u64 pool, poolpages, low, lowpages = 4;
static u64 E d_pages(u32 how, u32 type, u64 n, u64 *a) {
  u64 *p = *a == 0x7fffffff ? &low : &pool, *left = *a == 0x7fffffff ? &lowpages : &poolpages;
  if (n > *left) return 9;
  *a = *p; *p += n * 4096; *left -= n; return 0;
}
static u64 E d_handle(void *h, Guid *g, void **p) { return 14; }      /* no files yet */
static u64 E d_watchdog(u64 a, u64 b, u64 c, u16 *d) { return 0; }
static void goodbye(void *h) {       /* ExitBootServices, UEFI 2.10, 7.4: from here on no firmware, except to switch off */
  static u8 map[1 << 16]; u64 size, key, each, r; u32 ver; int k = 0;
  do { size = sizeof map; MUST(BOOTFN(56, u64 *, void *, u64 *, u64 *, u32 *)(&size, map, &key, &each, &ver) == 0); } while ((r = BOOTFN(232, void *, u64)(h, key)) && ++k < 3);      /* the first call may change the map */
  MUST(r == 0); __asm__("cli");
}
u64 E efi_main(void *h, Sys *s) {
  static Sys my; static Boot boot; static Out out; static In in;
  fw = S = s; piece = 256; setup(); win.mem = mem; win.cr3 = newcr3; win.tramp = tramp; piece = 1024;
  low = take(lowpages, 0x7fffffff); pool = ~0ULL; poolpages = 1024 * 256 + 512 + 257 + 1024;      /* what boot.c takes, with 1 GiB for nano; or with 256 MiB */
  if (fw->boot->pages(1, 2, poolpages, &pool)) poolpages -= 768 * 256, pool = take(poolpages, ~0ULL);
  screen_start(); goodbye(h); keys_start();
  boot.pages = d_pages; boot.wait = d_wait; boot.handle = d_handle; boot.watchdog = d_watchdog; out.str = d_str; out.clear = d_clear; in.key = d_key;
  my.in = &in; my.out = &out; my.boot = &boot; my.run = s->run; return box_main(h, &my);
}
