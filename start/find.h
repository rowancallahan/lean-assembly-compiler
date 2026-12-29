/* SPDX-License-Identifier: GPL-2.0-only
   Finds what is at a path, for loop.h: `path` says what it means, a volume and a question for nano's `fat` or our `dir`; these say which sector they want, until they have found it; `once` says whether a name stands once in its directory; `list` makes a text of a directory. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives, besides what loop.h needs: MB; nvols, at most 9; sectors(volume, first, how many), at most 128 of them. */
/* the question of n bytes at q, for FAT or DIR and volume v; the sectors that are wanted go behind it. Left at OUT: the answer. Its length, or 0: nothing there */
static u64 answer(int program, int v, u8 *q, u64 n) {
  for (;;) {
    memcpy(IN, q, n); u64 len = run(program, n); if (OUT[0] != 1) { MUST(OUT[0] == 0 || OUT[0] == 2); return OUT[0] ? len : 0; }
    u32 s = big4(OUT + 1); MUST(len == 5 && n + 516 <= MB); memcpy(q + n, OUT + 1, 4); memcpy(q + n + 4, sectors(v, s, 1), 512); n += 516;
  }
}
static long long find(const u8 *path, u32 k, u32 most, u8 *to) {
  static u8 q[MB], names[1 + 11 * 255], ans[6 + 4 * 65536]; MUST(nvols <= 9); IN[0] = nvols; for (int i = 0; i < nvols; i++) memcpy(IN + 1 + 4 * i, sectors(i, 0, 1) + 32, 4); memcpy(IN + 1 + 4 * nvols, path, k);
  u64 len = run(PATH, 1 + 4 * nvols + k); MUST(len >= 1); if (OUT[0] == 0) return -1;
  if (OUT[0] == 2) { MUST(len - 1 <= most); memcpy(to, OUT + 1, len - 1); return len - 1; }
  int v = OUT[1], dir = OUT[2]; u64 n = len - 3; MUST(OUT[0] == 1 && v < nvols && n == 1 + 11ull * OUT[3]); memcpy(names, OUT + 3, n);
  for (int i = 0; i < names[0]; i++) {      /* each name in its directory, which the names before it lead to */
    q[0] = i; memcpy(q + 1, names + 1, 11 * i); len = answer(DIR, v, q, 1 + 11 * i); if (len == 0) return -1;
    memcpy(q, names + 1 + 11 * i, 11); MUST(len + 10 <= MB); memcpy(q + 11, OUT + 1, len - 1); memcpy(IN, q, len + 10); MUST(run(ONCE, len + 10) == 1); if (OUT[0] != 1) return -1;
  }
  memcpy(q, names, n); len = answer(dir ? DIR : FAT, v, q, n); if (len == 0) return -1;
  if (dir) { MUST(len - 1 <= MB); memcpy(q, OUT + 1, len - 1); memcpy(IN, q, len - 1); len = run(LIST, len - 1); if (len > most) return -2; memcpy(to, OUT, len); return len; }
  MUST(len <= sizeof ans); memcpy(ans, OUT, len); u32 size = big4(ans + 2), at = 0; if (size > most) return -2;
  for (u32 c = 6; c < len; c += 4) { u32 m = size - at < ans[1] * 512u ? size - at : ans[1] * 512; memcpy(to + at, sectors(v, big4(ans + c), ans[1]), m); at += m; }
  MUST(at == size); return size;
}
