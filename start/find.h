/* SPDX-License-Identifier: GPL-2.0-only
   Finds what is at a path, for loop.h: `path` says what it means, a volume and a question for nano's `fat` or our `dir`; these say which sector they want, until they have found it; `once` says whether a name stands once in its directory; `list` makes a text of a directory; `tree` goes from one to the next for `find`. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives, besides what loop.h needs: MB; nvols, at most 9; sectors(volume, first, how many), at most 128 of them. */
/* A sector is read once for each command. `work` is about the time spent, 10^8 a second; over `allowed` nothing more is found */
static u8 kept[4096][512]; static u64 tags[4096], work, allowed;
static u8 *sector(int v, u32 s) {
  u64 name = (u64)(v + 1) << 32 | s, i = s % 4096; if (tags[i] != name) { memcpy(kept[i], sectors(v, s, 1), 512); tags[i] = name; work += 100000; }
  return kept[i];
}
/* the question of n bytes at q, for FAT or DIR and volume v; the sectors that are wanted go behind it. Left at OUT: the answer. Its length, or 0: nothing there */
static u64 answer(int program, int v, u8 *q, u64 n) {
  for (;;) {
    if (work > allowed) return 0;
    work += (n / 516) * (n / 516); memcpy(IN, q, n); u64 len = run(program, n); if (OUT[0] != 1) { MUST(OUT[0] == 0 || OUT[0] == 2); return OUT[0] ? len : 0; }
    u32 s = big4(OUT + 1); MUST(len == 5 && n + 516 <= MB); memcpy(q + n, OUT + 1, 4); memcpy(q + n + 4, sector(v, s), 512); n += 516;
  }
}
static long long look(const u8 *path, u32 k, u32 most, u8 *to) {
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
/* all below a directory, whose path ends in one `/`: `tree` for one after the other; Find.walk in ../spec/Find.lean */
static long long all(const u8 *path, u32 k, u32 most, u8 *to) {
  static u8 text[MB]; static u8 todo[MB]; u32 room = 500000, at = 0, n = k + 1; memcpy(todo, path, k); todo[k] = '\n';      /* todo: paths, each with a newline */
  if (look(path, k, MB, text) == -1) return -1;
  allowed = work + 500000000;
  for (int left = 999; n; left--) {
    MUST(left >= 0); u32 e = 0; while (todo[e] != '\n') e++; long long z = look(todo, e, 500000, text); if (z < 0) z = 0, IN[0] = 0; else IN[0] = 1;
    u8 *q = IN; q[1] = left >> 8; q[2] = left; q[3] = room >> 16; q[4] = room >> 8; q[5] = room; MUST(6 + n + 1 + z <= MB); memcpy(q + 6, todo, n); q[6 + n] = 0; memcpy(q + 7 + n, text, z);
    u64 len = run(TREE, 7 + n + z); for (n = 0; OUT[n]; n++) MUST(n < len); memcpy(todo, OUT, n); u32 piece = len - n - 1; if (at + piece > most) return -2; memcpy(to + at, OUT + n + 1, piece); at += piece; room = piece < room ? room - piece : 0;
  }
  return at;
}
static long long find(const u8 *path, u32 k, u32 most, u8 *to) {
  memset(tags, 0, sizeof tags); work = 0; allowed = ~0ULL;
  if (k < 2 || path[k - 1] != '/' || path[k - 2] != '/') return look(path, k, most, to);
  return k == 2 && nvols != 1 ? look(path, 1, most, to) : all(path, k - 1, most, to);
}
