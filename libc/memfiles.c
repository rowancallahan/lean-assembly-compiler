// SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/* FILES IN THE PROGRAM'S OWN MEMORY, a part of table.c (it includes this). Only if setup.mem is given. Nothing of them reaches a disk, and nothing is left when the program ends.
   One tree with what can only be read (the list of built-in files, the volume): a name that stands there cannot be made, changed, removed or renamed here (-EROFS). New names beside them are made here.
   At most MF_NODES files and folders, names from the root of at most 199 bytes, contents in pieces of 4096 bytes out of setup.mem; full: -ENOSPC. When real files come, this is what is exchanged. */
enum { MF_NODES = 256, MF_NAME = 200, MF_BLOCK = 4096, MF_END = 0xFFFF };
static struct mfile { char name[MF_NAME]; int used, dir, gone, opens; long size; unsigned short first; } mf[MF_NODES];
static unsigned short mf_next[MF_END]; static long mf_blocks;      /* 0: free; MF_END: the last of a file. Block 0 is not used */
static void mf_init(void) {
  zero(mf, sizeof mf); zero(mf_next, sizeof mf_next); mf_blocks = 0; if (!S.mem) return;
  mf_blocks = S.mem_len / MF_BLOCK; if (mf_blocks > MF_END) mf_blocks = MF_END;
  mf[0].used = mf[0].dir = 1; copy(mf[0].name, "tmp", 4);      /* a C library's tmpfile() makes its files there */
}
static int mf_same(const char *a, const char *b) { while (*a && *a == *b) a++, b++; return *a == *b; }
static struct mfile *mf_find(const char *full) { for (int i = 0; i < MF_NODES; i++) if (mf[i].used && !mf[i].gone && mf_same(mf[i].name, full)) return &mf[i]; return 0; }
/* `rest` of `name` below the folder `dir` ("" is the root), or 0 */
static const char *mf_below(const char *name, const char *dir) { if (!*dir) return *name ? name : 0; while (*dir) if (*name++ != *dir++) return 0; return *name == '/' ? name + 1 : 0; }
static unsigned short mf_block_of(struct mfile *f, long index, int make) {      /* its piece number `index`; 0: none (and no room, if `make`) */
  unsigned short *at = &f->first;
  for (long i = 0;; i++) {
    if (!*at || *at == MF_END) {
      if (!make) return 0;
      long b = 1; while (b < mf_blocks && mf_next[b]) b++; if (b >= mf_blocks) return 0;
      zero(S.mem + b * MF_BLOCK, MF_BLOCK); mf_next[b] = MF_END; *at = (unsigned short)b;
    }
    if (i == index) return *at;
    at = &mf_next[*at];
  }
}
static void mf_cut(struct mfile *f, long size) {      /* the size becomes `size`, which is not more than it was; what lies behind is free, and zero if the file grows again */
  long keep = (size + MF_BLOCK - 1) / MF_BLOCK; unsigned short *at = &f->first;
  for (long i = 0; i < keep && *at && *at != MF_END; i++) at = &mf_next[*at];
  for (unsigned short b = *at; b && b != MF_END;) { unsigned short n = mf_next[b]; mf_next[b] = 0; b = n; }
  *at = keep ? MF_END : 0;
  if (size % MF_BLOCK) { unsigned short b = mf_block_of(f, size / MF_BLOCK, 0); if (b) zero(S.mem + b * (long)MF_BLOCK + size % MF_BLOCK, MF_BLOCK - size % MF_BLOCK); }
  f->size = size;
}
static long mf_read(struct mfile *f, u8 *to, long n, long at) {
  if (at < 0 || n < 0) return -EINVAL;
  if (at >= f->size) return 0;
  if (n > f->size - at) n = f->size - at;
  for (long done = 0; done < n;) {
    long in = (at + done) % MF_BLOCK, k = MF_BLOCK - in < n - done ? MF_BLOCK - in : n - done; unsigned short b = mf_block_of(f, (at + done) / MF_BLOCK, 0);
    must(b); copy(to + done, S.mem + b * (long)MF_BLOCK + in, k); done += k;
  }
  return n;
}
static long mf_write(struct mfile *f, const u8 *from, long n, long at) {
  if (at < 0 || n < 0) return -EINVAL;
  long end = n ? at + n : 0;
  if (end > mf_blocks * MF_BLOCK) return -ENOSPC;
  if (end > f->size) {      /* every piece up to the end is there, also of a hole */
    for (long i = f->size / MF_BLOCK; i <= (end - 1) / MF_BLOCK; i++) if (!mf_block_of(f, i, 1)) { mf_cut(f, f->size); return -ENOSPC; }
    f->size = end;
  }
  for (long done = 0; done < n;) {
    long in = (at + done) % MF_BLOCK, k = MF_BLOCK - in < n - done ? MF_BLOCK - in : n - done; unsigned short b = mf_block_of(f, (at + done) / MF_BLOCK, 0);
    must(b); copy(S.mem + b * (long)MF_BLOCK + in, from + done, k); done += k;
  }
  return n;
}
static long mf_resize(struct mfile *f, long size) {
  if (size < 0) return -EINVAL;
  if (size <= f->size) { mf_cut(f, size); return 0; }
  u8 nothing = 0; long r = mf_write(f, &nothing, 1, size - 1); return r < 0 ? r : 0;
}
static void mf_drop(struct mfile *f) { f->gone = 1; if (!f->opens) { mf_cut(f, 0); f->used = 0; } }      /* an open file lives until it is closed */
static long mf_make(const char *full, int dir, struct mfile **out) {
  if (length(full) >= MF_NAME) return -ENAMETOOLONG;
  struct mfile *f = mf; while (f < mf + MF_NODES && f->used) f++; if (f == mf + MF_NODES) return -ENOSPC;
  zero(f, sizeof *f); f->used = 1; f->dir = dir; copy(f->name, full, length(full) + 1); *out = f; return 0;
}
/* all files in memory, in the order in which they were made: for a host that takes them out (net/linux.c, for the tests) */
void lb_files_give(void (*give)(const void *p, long n)) {
  for (int i = 0; i < MF_NODES; i++) {
    struct mfile *f = &mf[i]; if (!f->used || f->gone || f->dir) continue;
    char d[24]; int k = sizeof d; d[--k] = 0; long v = f->size; do d[--k] = '0' + v % 10; while (v /= 10);
    give(f->name, length(f->name) + 1); give(d + k, sizeof d - k);
    for (long at = 0; at < f->size; at += MF_BLOCK) { unsigned short b = mf_block_of(f, at / MF_BLOCK, 0); must(b); give(S.mem + b * (long)MF_BLOCK, f->size - at < MF_BLOCK ? f->size - at : MF_BLOCK); }
  }
}

/* Handing over: "NAME=/wN" (setup.keep). The words and the right are looked at before the program runs, the file and its size when it ends. Nothing of a file is written unless all of it fits */
static int number_in(const char *s, u64 *n); static const char *after(const char *s, const char *head);      /* table.c, below */
static int mf_keep_parts(const char *spec, char *name, u64 *n) {
  long at = -1; for (long i = 0; spec[i]; i++) if (spec[i] == '=') at = i;
  if (at < 1 || at >= MF_NAME || !after(spec + at + 1, "/w") || !number_in(spec + at + 3, n)) return 0;
  copy(name, spec, at); name[at] = 0; return 1;
}
static int mf_keep_no(const char *spec, const char *why) { lb_host_write(2, "keep: ", 6); lb_host_write(2, spec, length(spec)); lb_host_write(2, ": ", 2); lb_host_write(2, why, length(why)); lb_host_write(2, "; nothing written\n", 18); return 0; }
static void mf_keep_check(void) {
  must(S.nkeep >= 0 && S.nkeep <= 8 && (!S.nkeep || S.mem));
  for (int i = 0; i < S.nkeep; i++) { char name[MF_NAME]; u64 n;
    if (!mf_keep_parts(S.keep[i], name, &n)) { mf_keep_no(S.keep[i], "not NAME=/wN"); lb_host_exit(1); }
    if (n >= (u64)S.nwrite) { mf_keep_no(S.keep[i], "no such space of w:"); lb_host_exit(1); } }
}
static int mf_keep(const char *spec) {
  char name[MF_NAME]; u64 n; must(mf_keep_parts(spec, name, &n));
  struct mfile *f = mf_find(name); if (!f || f->dir) return mf_keep_no(spec, "the program made no such file");
  const struct table_space *w = &S.write[n]; if ((u64)f->size > w->count * 512) return mf_keep_no(spec, "the space of w: is too small for the file");
  for (u64 i = 0; i < w->count && (long)(i * 512) <= f->size; i++) { u8 b[512]; zero(b, 512); mf_read(f, b, 512, (long)(i * 512)); if (lb_host_write_block(w->first + i, b)) return mf_keep_no(spec, "the system refused the write"); }
  if (lb_host_flush()) return mf_keep_no(spec, "the disk did not take it");
  return 1;
}
