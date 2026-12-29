/* SPDX-License-Identifier: GPL-2.0-only
   The loop around nano/step.lean: calls it, does what it asks for, calls it again. It knows nothing about commands, lines or rows. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives: MUST(c), stops the machine; memcpy; IN, OUT, where a program finds its input and leaves its output; run(program, length), the length of the output, or -1: the program gave up, its memory or a list was too small; go(..), the same, where that must not be;
   file(path, length, most, to), the length, or -1: no such file, -2: more than `most`; key(); show(rows of cells). */
enum { STEP, CAT, ECHO, GREP, HEAD, SORT, WC, TAIL, FAT, PIXELS, DIR, PATH, LIST, ONCE, TREE };      /* 1 to 7 are the numbers that step.lean uses */
static long long run(int k, u64 n); static long long file(const u8 *path, u32 n, u32 most, u8 *to); static u8 key(void); static void show(const u8 *rows);
static u8 state[1 << 20], event[1 << 20];
static u64 go(int k, u64 n) { long long z = run(k, n); MUST(z >= 0); return z; }
static u32 big4(const u8 *p) { return (u32)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
static void loop(u32 cols, u32 rows) {
  MUST(cols >= 45 && cols <= 253 && rows >= 16 && rows <= 255 && rows * (cols + 2) <= 60000 / 2);      /* what the theorem and the memory need */
  u64 ns = 10 + rows * (cols + 2) * 2, ne = 0; for (u64 i = 0; i < ns; i++) state[i] = 0;
  state[0] = cols; state[1] = rows; state[3] = 5;
  for (;;) {
    MUST(4 + ne + ns <= 1 << 20); IN[0] = ne >> 24; IN[1] = ne >> 16; IN[2] = ne >> 8; IN[3] = ne; memcpy(IN + 4, event, ne); memcpy(IN + 4 + ne, state, ns);
    u64 n = go(STEP, 4 + ne + ns); MUST(n >= 5); u32 k = OUT[0]; u64 np = big4(OUT + 1); MUST(5 + np <= n && n - 5 - np <= sizeof state);
    ns = n - 5 - np; memcpy(state, OUT + 5 + np, ns); u8 *p = OUT + 5;
    if (k == 0) { MUST(np == rows * (cols + 2) * 2); show(p); event[0] = key(); ne = 1; }
    else if (k == 1) { MUST(np >= 4); u32 most = big4(p); MUST(most <= 900000); static u8 path[256]; MUST(np - 4 < sizeof path); memcpy(path, p + 4, np - 4); long long f = file(path, np - 4, most, event + 1); event[0] = f == -1 ? 0 : f == -2 ? 1 : 2; ne = f < 0 ? 1 : 1 + f; }
    else if (k == 2) { MUST(np >= 1 && p[0] >= 1 && p[0] <= 7); u32 t = p[0], lines = 0; memcpy(event, p + 1, np - 1); for (u64 i = 1; i < np - 1; i++) lines += event[i] == '\n'; memcpy(IN, event, np - 1);
      long long z = t == SORT && lines > 100000 ? -1 : run(t, np - 1); u64 s = t != ECHO; MUST(z == -1 || z >= s); n = z; event[0] = z >= 0 && n - s <= 900000 ? 2 : 1; ne = 1; if (event[0] == 2) memcpy(event + 1, OUT, n), ne = 1 + n; }
    else { MUST(k == 4 && np == 0); ne = 0; }
  }
}
