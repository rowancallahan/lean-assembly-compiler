/* SPDX-License-Identifier: GPL-2.0-only
   Finds what is at a path, for loop.h: `path` says what it means, a volume and a question for nano's `fat` or our `dir`; these say which sector they want, until they have found it; `once` says whether a name stands once in its directory; `list` makes a text of a directory; `tree` goes from one to the next for `find`. UNPROVEN GLUE; the same text is used in the firmware (boot.c) and under Linux (../test/host.c).
   Whoever includes it gives, besides what loop.h needs: MB; sectors(volume, first, how many), at most 128 of them, or 0: they cannot be read, or are not there; and it calls volume() for each disk at the start. Nothing that a disk says or does may end in MUST: it only makes its own files impossible to open. */
/* For `path`: how many volumes, then for each of the first 9 what the firmware and its first sector s say; path.lean decides which are opened. No FAT32 (perhaps a partition table): left out. 1: it has a number */
static u8 *sectors(int i, u32 at, u32 n);
static u8 heads[1 + 15 * 9]; static u32 nvols, clusters[9];      /* clusters: the first sector behind the tables */
static int volume(int reads, u32 bytes, u32 has, const u8 *s) {
  if (reads && !(s[510] == 0x55 && s[511] == 0xAA && s[11] == 0 && (s[12] == 2 || s[12] == 4 || s[12] == 8 || s[12] == 16) && s[16] && !s[17] && !s[18] && !s[22] && !s[23])) return 0;
  if (heads[0] < 255) heads[0]++;
  if (nvols == 9) return 0;
  u8 *h = heads + 1 + 15 * nvols; h[0] = reads; for (int i = 0; i < 4; i++) h[1 + i] = bytes >> 8 * i, h[5 + i] = has >> 8 * i;
  if (reads) h[9] = s[11], h[10] = s[12], memcpy(h + 11, s + 32, 4), clusters[nvols] = (s[14] | s[15] << 8) + s[16] * (s[36] | s[37] << 8 | s[38] << 16 | (u32)s[39] << 24);
  nvols++; return 1;
}
/* A sector is read once for each command. `work` is about the time spent, 10^8 a second; over `allowed`, or if a sector cannot be read, nothing is found. The parts were measured: a round takes time for each two sectors that it has, and 90 times that for each sector of the table */
static u8 kept[4096][512]; static u64 tags[4096], work, allowed;
static u8 *sector(int v, u32 s) {
  u64 name = (u64)(v + 1) << 32 | s, i = s % 4096; if (tags[i] == name) return kept[i];
  u8 *b = sectors(v, s, 1); work += b ? 100000 : 100000000; if (!b) return 0;
  memcpy(kept[i], b, 512); tags[i] = name; return kept[i];
}
/* the question of n bytes at q, for FAT or DIR and volume v; the sectors that are wanted go behind it. Left at OUT: the answer. Its length, or 0: nothing there */
static u64 answer(int program, int v, u8 *q, u64 n) {
  for (u64 k = 0, table = 0;; k++) {
    if (work > allowed || n > MB) return 0;
    work += k * k + 90 * table * k; memcpy(IN, q, n); long long len = run(program, n); if (len < 0) return 0; if (OUT[0] != 1) { MUST(OUT[0] == 0 || OUT[0] == 2); return OUT[0] ? len : 0; }
    u32 s = big4(OUT + 1); MUST(len == 5); u8 *b = sector(v, s); if (!b) return 0;
    table += s < clusters[v]; memcpy(q + n, OUT + 1, 4); memcpy(q + n + 4, b, 512); n += 516;
  }
}
static int listed;      /* the last text that look() found is the list of the volumes */
static long long look(const u8 *path, u32 k, u32 most, u8 *to) {
  static u8 q[MB + 516], names[1 + 11 * 255], ans[6 + 4 * 65536]; u64 h = 1 + 15 * nvols; memcpy(IN, heads, h); memcpy(IN + h, path, k);
  u64 len = go(PATH, h + k); MUST(len >= 1); listed = OUT[0] == 2; if (OUT[0] == 0) return -1;
  if (OUT[0] == 2) { MUST(len - 1 <= most); memcpy(to, OUT + 1, len - 1); return len - 1; }
  int v = OUT[1], dir = OUT[2]; u64 n = len - 3; MUST(OUT[0] == 1 && v < (int)nvols && n == 1 + 11ull * OUT[3]); memcpy(names, OUT + 3, n);
  for (int i = 0; i < names[0]; i++) {      /* each name in its directory, which the names before it lead to */
    q[0] = i; memcpy(q + 1, names + 1, 11 * i); len = answer(DIR, v, q, 1 + 11 * i); if (len == 0) return -1;
    memcpy(q, names + 1 + 11 * i, 11); if (len + 10 > MB) return -1; memcpy(q + 11, OUT + 1, len - 1); memcpy(IN, q, len + 10); MUST(go(ONCE, len + 10) == 1); if (OUT[0] != 1) return -1;
  }
  memcpy(q, names, n); len = answer(dir ? DIR : FAT, v, q, n); if (len == 0) return -1;
  if (dir) { if (len - 1 > MB) return -1; memcpy(q, OUT + 1, len - 1); memcpy(IN, q, len - 1); long long z = run(LIST, len - 1); if (z < 0) return -1; if (z > most) return -2; memcpy(to, OUT, z); return z; }
  MUST(len <= sizeof ans); memcpy(ans, OUT, len); u32 size = big4(ans + 2), at = 0; if (size > most) return -2;
  for (u32 c = 6; c < len; c += 4) { u32 m = size - at < ans[1] * 512u ? size - at : ans[1] * 512; u8 *b = sectors(v, big4(ans + c), ans[1]); if (!b) return -1; memcpy(to + at, b, m); at += m; }
  MUST(at == size); return size;
}
/* all below a directory, whose path ends in one `/`: `tree` for one after the other; Find.walk in ../spec/Find.lean */
static long long all(const u8 *path, u32 k, u32 most, u8 *to) {
  static u8 text[MB]; static u8 todo[MB]; u32 room = 500000, at = 0, n = k + 1; memcpy(todo, path, k); todo[k] = '\n';      /* todo: paths, each with a newline */
  if (look(path, k, MB, text) == -1) return -1;
  if (listed) return look(path, k, most, to);
  allowed = work + 500000000;
  for (int left = 999; n; left--) {
    MUST(left >= 0); u32 e = 0; while (todo[e] != '\n') e++; long long z = look(todo, e, 500000, text); if (z < 0) z = 0, IN[0] = 0; else IN[0] = 1;
    u8 *q = IN; q[1] = left >> 8; q[2] = left; q[3] = room >> 16; q[4] = room >> 8; q[5] = room; MUST(6 + n + 1 + z <= MB); memcpy(q + 6, todo, n); q[6 + n] = 0; memcpy(q + 7 + n, text, z);
    long long len = run(TREE, 7 + n + z); if (len < 0) return -1; for (n = 0; OUT[n]; n++) MUST(n < len); memcpy(todo, OUT, n); u32 piece = len - n - 1; if (at + piece > most) return -2; memcpy(to + at, OUT + n + 1, piece); at += piece; room = piece < room ? room - piece : 0;
  }
  return at;
}
static long long find(const u8 *path, u32 k, u32 most, u8 *to) {
  memset(tags, 0, sizeof tags); work = 0; allowed = 1000000000;
  return k < 2 || path[k - 1] != '/' || path[k - 2] != '/' ? look(path, k, most, to) : all(path, k - 1, most, to);
}
