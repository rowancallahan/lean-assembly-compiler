/* SPDX-License-Identifier: GPL-2.0-only
   Finds what is at a path, for loop.h: `path` says what it means, a volume and a question for nano's `fat` or our `dir`; these say which sector they want, until they have found it; `list` makes a text of a directory. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives, besides what loop.h needs: MB; nvols, at most 9; sectors(volume, first, how many), at most 128 of them. */
static long long find(const u8 *path, u32 k, u32 most, u8 *to) {
  static u8 q[MB], ans[6 + 4 * 65536]; MUST(nvols <= 9); IN[0] = nvols; for (int i = 0; i < nvols; i++) memcpy(IN + 1 + 4 * i, sectors(i, 0, 1) + 32, 4); memcpy(IN + 1 + 4 * nvols, path, k);
  u64 len = run(PATH, 1 + 4 * nvols + k); MUST(len >= 1); if (OUT[0] == 0) return -1;
  if (OUT[0] == 2) { MUST(len - 1 <= most); memcpy(to, OUT + 1, len - 1); return len - 1; }
  int v = OUT[1], dir = OUT[2]; u64 n = len - 3; MUST(OUT[0] == 1 && v < nvols && n == 1 + 11ull * OUT[3]); memcpy(q, OUT + 3, n);
  for (;;) {
    memcpy(IN, q, n); len = run(dir ? DIR : FAT, n); if (OUT[0] == 0) return -1;
    if (OUT[0] == 1) { u32 s = big4(OUT + 1); MUST(len == 5 && n + 516 <= MB); memcpy(q + n, OUT + 1, 4); memcpy(q + n + 4, sectors(v, s, 1), 512); n += 516; continue; }
    MUST(OUT[0] == 2); if (dir) { MUST(len - 1 <= MB); memcpy(q, OUT + 1, len - 1); memcpy(IN, q, len - 1); len = run(LIST, len - 1); if (len > most) return -2; memcpy(to, OUT, len); return len; }
    MUST(len <= sizeof ans); memcpy(ans, OUT, len); u32 size = big4(ans + 2), at = 0; if (size > most) return -2;
    for (u32 c = 6; c < len; c += 4) { u32 m = size - at < ans[1] * 512u ? size - at : ans[1] * 512; memcpy(to + at, sectors(v, big4(ans + c), ans[1]), m); at += m; }
    MUST(at == size); return size;
  }
}
