/* drivers: the command line of ../uefi/boot.c, which is included here unchanged, on devices of our own instead of the firmware's. UNPROVEN GLUE around the programs in nano/.
   boot.c asks a table `Sys` for everything. It gets one of ours: the text goes to `put`, and before each wait for a key nano/screen makes a picture of it, which is copied to the framebuffer. */
#define efi_main box_main
#include "../uefi/boot.c"
#undef efi_main
#include "drv.h" /* made by image.sh: blob_screen, .. and blob_font */
static Sys *fw;                                                      /* the firmware's own table */
#define BOOTFN(off, ...) ((u64 (E *)(__VA_ARGS__))*(u64 *)((u8 *)fw->boot + off))      /* a boot service by its place in the table, UEFI 2.10, 4.4 */
static void die(const char *s);
#undef MUST
#define MUST(c) do { if (!(c)) die(#c); } while (0)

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
  for (u32 i = 0; i < n; i++) if (DOUT[i] != old[i]) {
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
  for (const char *p = "STOP: "; *p; p++) __asm__("outb %b0, %w1" : : "a"(*p), "d"(0x3f8));
  for (; *s; s++) __asm__("outb %b0, %w1" : : "a"(*s), "d"(0x3f8));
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

static u64 E d_wait(u64 n, void **ev, u64 *which) { render(); return fw->boot->wait(n, ev, which); }
u64 E efi_main(void *h, Sys *s) {
  static Sys my; static Boot boot; static Out out;
  fw = S = s; piece = 256; setup(); win.mem = mem; win.cr3 = newcr3; win.tramp = tramp; piece = 1024;
  screen_start();
  boot = *s->boot; boot.wait = d_wait; out.str = d_str; out.clear = d_clear; my = *s; my.boot = &boot; my.out = &out;
  return box_main(h, &my);
}
