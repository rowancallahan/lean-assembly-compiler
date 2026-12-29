/* SPDX-License-Identifier: GPL-2.0-only
   Finds a file, or a directory as text, for loop.h: calls nano's `fat` or our `dir`, which say which sector they want, until they have found it. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives, besides what loop.h needs: MB; memset; nvols; sectors(volume, first, how many), at most 128 of them. */
static int name83(const u8 *w, u32 k, u8 *q) {      /* "dir/a.txt" -> 2, "DIR        ", "A       TXT"; "" -> 0; -1 if it is not such a path */
  int n = 0, i = 0, dot = 0; memset(q + 1, ' ', 11 * 16); q[0] = 0; if (!k) return 0;
  for (const u8 *e = w + k;; w++) {
    if (w == e || *w == '/') { if (!i || ++n == 16) return -1; if (w == e) break; i = dot = 0; continue; }
    if (*w == '.') { if (dot || !i) return -1; dot = 1; i = 8; continue; }
    if (*w <= 32 || *w > 126 || i == (dot ? 11 : 8)) return -1;
    q[1 + 11 * n + i++] = *w >= 'a' && *w <= 'z' ? *w - 32 : *w;
  }
  return q[0] = n;
}
static long long find(const u8 *path, u32 k, u32 most, u8 *to) {      /* the first volume that has it. A path that ends in / is a directory */
  static u8 q[MB], ans[6 + 4 * 65536]; int dir = k && path[k - 1] == '/'; int names = name83(path, k - dir, q); if (names < !dir) return -1;
  for (int i = 0; i < nvols; i++) for (u64 n = 1 + 11 * names;;) {
    memcpy(IN, q, n); u64 len = run(dir ? DIR : FAT, n); if (OUT[0] == 0) break;
    if (OUT[0] == 1) { u32 s = big4(OUT + 1); MUST(len == 5 && n + 516 <= MB); memcpy(q + n, OUT + 1, 4); memcpy(q + n + 4, sectors(i, s, 1), 512); n += 516; continue; }
    MUST(OUT[0] == 2); if (dir) { if (len - 1 > most) return -2; memcpy(to, OUT + 1, len - 1); return len - 1; }
    MUST(len <= sizeof ans); memcpy(ans, OUT, len); u32 size = big4(ans + 2), at = 0; if (size > most) return -2;
    for (u32 c = 6; c < len; c += 4) { u32 m = size - at < ans[1] * 512u ? size - at : ans[1] * 512; memcpy(to + at, sectors(i, big4(ans + c), ans[1]), m); at += m; }
    MUST(at == size); return size;
  }
  return -1;
}
