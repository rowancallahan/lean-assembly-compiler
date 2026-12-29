/* SPDX-License-Identifier: GPL-2.0-only
   Does what nano/drive.lean says, record by record, and decides nothing. To be replaced by assembly that is proved. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives: MUST(c), stops the machine; memcpy; W, 32 MiB, all zero at the start, the memory of which drive.lean speaks: and behind it 2 MiB for the records; programs find their input at W and leave their output at W + OUT, but drive at W + SIZE;
   run(program, length), the length of the output, or -1: it gave up; fetch(device, sector, bytes), puts them to W + SEC, 0 if it cannot; key(); lines(from, bytes in a line, the first, how many): to the screen. */
enum { STEP, CAT, ECHO, GREP, HEAD, SORT, WC, TAIL, FAT, PIXELS, DIR, PATH, LIST, ONCE, TREE, DRIVE, SWAP, PROGRAMS };
enum { SIZE = 32 << 20, OUT = 2 << 20, CELLS = 0x1200000, INFO = 0x1300000, SEC = 0x1320000, FONT = 0x1340000 };
/* At INFO, numbers of 4 bytes: width, height, pixels in a line, format, bytes of the screen, how many devices; from byte 32 on 16 bytes for each device: is a disk there? the length of a sector; the number of the last one, 8 bytes. At FONT the font. */
static long long run(u32 program, u64 n); static int fetch(u32 device, u32 sector, u32 bytes); static u32 key(void); static void lines(const u8 *from, u32 wide, u32 y, u32 n);
static void base(void) {
  const u32 *rec = (u32 *)(W + SIZE), *r = rec, first[4] = {DRIVE, 384, 0, 3}; memcpy(W + SIZE, first, 16); u64 *cell = (u64 *)(W + CELLS);
  for (;;) {
    MUST(r + 4 <= rec + (1 << 19)); u32 a = r[0], b = r[1], c = r[2], k = r[3]; r += 4;
    if (k == 1) { MUST(a <= SIZE && c <= SIZE - a && b <= SIZE && c <= SIZE - b); memcpy(W + b, W + a, c); }
    else if (k == 2) { MUST(a <= SIZE - 8); memcpy(W + a, r - 3, 8); }
    else if (k == 3) {
      MUST(a < PROGRAMS && b <= 1 << 20); long long n = run(a, b);
      if (a == DRIVE) { MUST(n > 0); r = rec; } else cell[0] = n < 0, cell[1] = n < 0 ? 0 : n;
    } else if (k == 4) { MUST(c <= 65536); cell[2] += !fetch(a, b, c); }
    else if (k == 5) cell[3] = key();
    else { MUST(k % 256 == 6); MUST(a <= SIZE && (u64)c * (k / 256) <= SIZE - a); lines(W + a, k / 256, b, c); }
  }
}
