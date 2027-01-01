// SPDX-License-Identifier: GPL-2.0-only
/* See table.h. The FAT32 reader knows short names (8.3) only, not case; long names are passed over. A damaged volume stops the program. */
#include "table.h"
typedef unsigned char u8; typedef unsigned int u32; typedef unsigned long long u64;
enum { EPERM = 1, ENOENT = 2, EIO = 5, EBADF = 9, ENOMEM = 12, EACCES = 13, ENOTDIR = 20, EISDIR = 21, EINVAL = 22, EMFILE = 24, ENOTTY = 25, ESPIPE = 29, EROFS = 30, ENOSYS = 38 };
#define NFD 32
enum { FREE, IN, OUT, ERR, FIL };
struct node { const u8 *mem; u32 cluster; long size; int dir, ino; };
struct open { int refs, kind; struct node n; long pos; u32 at, at_index; };   /* at: the cluster number at_index of the file, as last found */
struct iovec { u8 *base; long len; };
struct stat { u64 dev, ino, nlink; u32 mode, uid, gid, pad; u64 rdev; long size, blksize, blocks, times[6], unused[3]; };
_Static_assert(sizeof(struct stat) == 144, "as Linux on x86-64");
static struct table_setup S;
static struct open opens[NFD]; static struct open *fds[NFD];
static long brk_used, map_used;
static struct { u32 spc, reserved, data, clusters, root; int ready; } V;
static u8 fat_block[512], data_block[512], copy_buf[4096]; static u64 fat_tag, data_tag;

static long length(const char *s) { long n = 0; while (s[n]) n++; return n; }
static void copy(void *to, const void *from, long n) { u8 *t = to; const u8 *f = from; while (n--) *t++ = *f++; }
static void zero(void *to, long n) { u8 *t = to; while (n--) *t++ = 0; }
static void say(const char *what, long n) {
  char b[24]; int i = 23; unsigned long u = n < 0 ? -(unsigned long)n : (unsigned long)n; b[i] = '\n';
  do b[--i] = '0' + u % 10; while (u /= 10);
  if (n < 0) b[--i] = '-';
  host_write(2, what, length(what)); host_write(2, b + i, 24 - i);
}
#define must(c) ((c) ? (void)0 : (say("table: not true, line ", __LINE__), host_exit(125)))

/* ---- FAT32, read only */
static long block(u64 b, u8 *to, u64 *tag) {          /* block b of the volume */
  if (b >= S.disk_count) { say("table: block outside of the volume ", b); host_exit(125); }
  if (*tag == b + 1) return 0;
  long r = host_read_block(S.disk_first + b, to); *tag = r ? 0 : b + 1; return r;
}
static u32 le2(const u8 *p) { return p[0] | p[1] << 8; }
static u32 le4(const u8 *p) { return le2(p) | (u32)le2(p + 2) << 16; }
static long mount(void) {
  if (V.ready) return 0;
  long r = block(0, data_block, &data_tag); if (r) return r;
  const u8 *b = data_block; must(le2(b + 510) == 0xAA55 && le2(b + 11) == 512 && b[13] && le2(b + 17) == 0);
  V.spc = b[13]; V.reserved = le2(b + 14); V.data = V.reserved + b[16] * le4(b + 36); V.root = le4(b + 44);
  u32 total = le4(b + 32); if (total > S.disk_count) return -EACCES;       /* the right does not cover the volume */
  must(V.data < total);
  V.clusters = (total - V.data) / V.spc; V.ready = 1; return 0;
}
static long next_cluster(u32 c, u32 *next) {          /* 0 in *next: the chain ends */
  must(c >= 2 && c < V.clusters + 2);
  long r = block(V.reserved + c / 128, fat_block, &fat_tag); if (r) return r;
  u32 n = le4(fat_block + 4 * (c % 128)) & 0x0FFFFFFF; *next = n >= 0x0FFFFFF8 ? 0 : n; return 0;
}
static u8 upper(u8 c) { return c >= 'a' && c <= 'z' ? c - 32 : c; }
static int named(const u8 *entry, const char *p, long n) {   /* is the name of n letters at p the entry's? */
  u8 want[11]; long i = 0, k = 0; for (int j = 0; j < 11; j++) want[j] = ' ';
  if (p[0] == '.') { if (n > 2 || (n == 2 && p[1] != '.')) return 0; for (; i < n; i++) want[i] = '.'; }
  else {
    for (; i < n && p[i] != '.'; i++) { if (k == 8) return 0; want[k++] = upper(p[i]); }
    if (i < n) { i++; for (k = 8; i < n; i++) { if (k == 11 || p[i] == '.') return 0; want[k++] = upper(p[i]); } }
  }
  for (int j = 0; j < 11; j++) if (entry[j] != want[j]) return 0;
  return 1;
}
static long in_dir(u32 cluster, const char *p, long n, struct node *out) {
  for (u32 hops = 0; cluster; hops++) {
    must(hops <= V.clusters && cluster >= 2 && cluster < V.clusters + 2);
    for (u32 s = 0; s < V.spc; s++) {
      u64 b = V.data + (u64)(cluster - 2) * V.spc + s; long r = block(b, data_block, &data_tag); if (r) return r;
      for (int i = 0; i < 512; i += 32) {
        const u8 *e = data_block + i;
        if (!e[0]) return -ENOENT;
        if (e[0] == 0xE5 || (e[11] & 0x08) || !named(e, p, n)) continue;     /* 0x08: the volume's name, and every piece of a long name */
        out->mem = 0; out->dir = !!(e[11] & 0x10); out->size = out->dir ? 0 : le4(e + 28); out->cluster = le2(e + 26) | le2(e + 20) << 16;
        if (out->dir && !out->cluster) out->cluster = V.root;
        out->ino = b * 16 + i / 32 + 100; return 0;
      }
    }
    long r = next_cluster(cluster, &cluster); if (r) return r;
  }
  return -ENOENT;
}
static long lookup(const char *path, struct node *out) {
  if (!path[0]) return -ENOENT;
  const char *p = path; while (*p == '/' || (p[0] == '.' && p[1] == '/')) p += *p == '/' ? 1 : 2;
  for (long i = 0; i < S.nfiles; i++) {
    const char *a = S.files[i].name, *b = p; while (*a && *a == *b) a++, b++;
    if (!*a && !*b) { *out = (struct node){ S.files[i].data, 0, S.files[i].size, 0, i + 2 }; return 0; }
  }
  if (!S.disk_count) return S.nfiles ? -ENOENT : -EACCES;
  long r = mount(); if (r) return r;
  *out = (struct node){ 0, V.root, 0, 1, 99 };
  while (*p) {
    long n = 0; while (p[n] && p[n] != '/') n++;
    if (!out->dir) return -ENOTDIR;
    if (!(n == 1 && p[0] == '.')) { r = in_dir(out->cluster, p, n, out); if (r) return r; }
    p += n; while (*p == '/') p++;
  }
  return 0;
}
static long file_read(struct open *o, u8 *to, long n, long at) {
  if (at < 0 || n < 0) return -EINVAL;
  if (at >= o->n.size) return 0;
  if (n > o->n.size - at) n = o->n.size - at;
  if (o->n.mem) { copy(to, o->n.mem + at, n); return n; }
  long done = 0, per = 512L * V.spc;
  while (done < n) {
    long here = at + done; u32 index = here / per;
    if (!o->at || index < o->at_index) { o->at = o->n.cluster; o->at_index = 0; }
    while (o->at_index < index) { long r = next_cluster(o->at, &o->at); if (r) return done ? done : r; must(o->at); o->at_index++; }
    must(o->at >= 2 && o->at < V.clusters + 2);
    long r = block(V.data + (u64)(o->at - 2) * V.spc + here % per / 512, data_block, &data_tag); if (r) return done ? done : r;
    long k = 512 - here % 512; if (k > n - done) k = n - done;
    copy(to + done, data_block + here % 512, k); done += k;
  }
  return done;
}

/* ---- descriptors */
static struct open *get(long d) { return d >= 0 && d < NFD ? fds[d] : 0; }
static long free_fd(long from) { for (long d = from; d < NFD; d++) if (!fds[d]) return d; return -EMFILE; }
static void shut(long d) { fds[d]->refs--; fds[d] = 0; }
static long do_open(const char *path, long flags) {
  if ((flags & 3) || (flags & 01100)) return -EROFS;                 /* for writing, O_CREAT, O_TRUNC */
  struct node n; long r = lookup(path, &n); if (r) return r;
  if (n.dir) return -EISDIR;
  long d = free_fd(0); if (d < 0) return d;
  struct open *o = opens; while (o->refs) o++;                       /* there are as many as descriptors */
  *o = (struct open){ 1, FIL, n, 0, 0, 0 }; fds[d] = o; return d;
}
static long do_read(long d, u8 *to, long n, long at) {               /* at -1: at the position, which moves */
  struct open *o = get(d); if (!o || o->kind == OUT || o->kind == ERR) return -EBADF;
  long r = file_read(o, to, n, at < 0 ? o->pos : at); if (at < 0 && r > 0) o->pos += r; return r;
}
static long do_write(long d, const u8 *from, long n) {
  struct open *o = get(d); if (!o || (o->kind != OUT && o->kind != ERR)) return -EBADF;
  if (n < 0) return -EINVAL;
  return n ? host_write(o->kind == OUT ? 1 : 2, from, n) : 0;
}
static long do_stat(const struct node *n, int tty, struct stat *s) {
  zero(s, sizeof *s); s->dev = 1; s->nlink = 1; s->blksize = 4096;
  s->mode = tty ? 020620 : n->dir ? 040555 : 0100444; s->ino = tty ? 1 : n->ino;
  if (!tty) { s->size = n->size; s->blocks = (n->size + 511) / 512; }
  return 0;
}
static long stat_fd(long d, struct stat *s) { struct open *o = get(d); return o ? do_stat(&o->n, o->kind == OUT || o->kind == ERR, s) : -EBADF; }
static long do_mmap(long at, long len, long prot, long flags, long d, long off) {
  if (at || (flags & 0x10)) { say("table: mmap at a chosen address ", at); return -EINVAL; }
  if (len <= 0 || len > S.map_len - map_used) return -ENOMEM;
  if (prot & 4) return -EACCES;                                      /* no memory that can be run */
  u8 *to = S.map + map_used;
  if (!(flags & 0x20)) {                                             /* a file: a private copy */
    if ((flags & 1) && (prot & 2)) return -EACCES;
    long r = do_read(d, to, len, off); if (r < 0) return r;
  }
  map_used += (len + 4095) & ~4095L; return (long)to;                /* never given out twice, so zero */
}

void table_init(const struct table_setup *s) {
  S = *s; brk_used = map_used = 0; V.ready = 0; fat_tag = data_tag = 0;
  for (int d = 0; d < NFD; d++) { fds[d] = 0; opens[d].refs = 0; }
  for (int d = 0; d < 3; d++) { opens[d] = (struct open){ 1, d + IN, { 0, 0, 0, 0, 1 }, 0, 0, 0 }; fds[d] = &opens[d]; }
  opens[0].n = (struct node){ S.in, 0, S.in_size, 0, 98 }; if (!S.in) must(!S.in_size);
}

long answer(long number, long a, long b, long c, long d, long e, long f) {
  switch (number) {
  case 0: return do_read(a, (u8 *)b, c, -1);                                                    /* read */
  case 17: return d < 0 ? -EINVAL : do_read(a, (u8 *)b, c, d);                                  /* pread64 */
  case 1: return do_write(a, (u8 *)b, c);                                                       /* write */
  case 19: case 20: {                                                                           /* readv, writev */
    const struct iovec *v = (void *)b; long all = 0;
    for (long i = 0; i < c; i++) {
      long r = number == 19 ? do_read(a, v[i].base, v[i].len, -1) : do_write(a, v[i].base, v[i].len);
      if (r < 0) return all ? all : r;
      all += r; if (r < v[i].len) break;
    }
    return all; }
  case 40: {                                                                                    /* sendfile */
    struct open *o = get(b); if (!o || o->kind != FIL) return -EINVAL;
    long *off = (long *)c, at = off ? *off : o->pos, all = 0;
    while (all < d) {
      long r = file_read(o, copy_buf, d - all < 4096 ? d - all : 4096, at + all); if (r < 0) return all ? all : r; if (!r) break;
      long w = do_write(a, copy_buf, r); if (w < 0) return all ? all : w; all += w; if (w < r) break;
    }
    if (off) *off = at + all; else o->pos = at + all;
    return all; }
  case 2: return do_open((char *)a, b);                                                         /* open */
  case 257: if ((int)a != -100 && ((char *)b)[0] != '/') return -ENOTDIR; return do_open((char *)b, c);   /* openat */
  case 3: if (!get(a)) return -EBADF; shut(a); return 0;                                        /* close */
  case 32: case 33: case 292: {                                                                 /* dup, dup2, dup3 */
    if (!get(a)) return -EBADF;
    long to = number == 32 ? free_fd(0) : b; if (to < 0 || to >= NFD) return number == 32 ? to : -EBADF;
    if (to == a) return number == 292 ? -EINVAL : to;
    struct open *o = get(a); o->refs++; if (fds[to]) shut(to); fds[to] = o; return to; }
  case 8: {                                                                                     /* lseek */
    struct open *o = get(a); if (!o) return -EBADF; if (o->kind != FIL) return -ESPIPE;
    long p = c == 0 ? b : c == 1 ? o->pos + b : c == 2 ? o->n.size + b : -1;
    return p < 0 ? -EINVAL : (o->pos = p); }
  case 5: return stat_fd(a, (void *)b);                                                         /* fstat */
  case 4: case 6: case 262: {                                                                   /* stat, lstat, newfstatat */
    const char *p = (char *)(number == 262 ? b : a); struct stat *s = (void *)(number == 262 ? c : b);
    if (number == 262) { if (!p[0] && (d & 0x1000)) return stat_fd(a, s); if ((int)a != -100 && p[0] != '/') return -ENOTDIR; }
    struct node n; long r = lookup(p, &n); return r ? r : do_stat(&n, 0, s); }
  case 72: {                                                                                    /* fcntl: F_GETFD, F_SETFD, F_GETFL */
    struct open *o = get(a); if (!o) return -EBADF;
    return b == 1 || b == 2 ? 0 : b == 3 ? o->kind == OUT || o->kind == ERR : -EINVAL; }
  case 16: return -ENOTTY;                                                                      /* ioctl */
  case 12: {                                                                                    /* brk */
    long to = a - (long)S.brk;
    if (a && to >= 0 && to <= S.brk_len) { if (to < brk_used) zero(S.brk + to, brk_used - to); brk_used = to; }
    return (long)S.brk + brk_used; }
  case 9: return do_mmap(a, b, c, d, e, f);                                                     /* mmap */
  case 11: case 28: return 0;                                                                   /* munmap, madvise: nothing is given back */
  case 10: return c & 4 ? -EACCES : 0;                                                          /* mprotect: a pretence, nothing becomes read only */
  case 158: return a == 0x1002 ? host_set_fs(b) : -EINVAL;                                      /* arch_prctl: ARCH_SET_FS */
  case 218: case 39: case 186: return 1;                                                        /* set_tid_address, getpid, gettid */
  case 273: return 0;                                                                           /* set_robust_list */
  case 102: case 104: case 107: case 108: return 0;                                             /* getuid .. getegid */
  case 302: if (a || c || b != 3) return -EPERM; if (d) ((long *)d)[0] = ((long *)d)[1] = 1 << 20; return 0;   /* prlimit64: the stack's size */
  case 267: return -ENOENT;                                                                     /* readlinkat */
  case 318: return host_random((void *)a, b);                                                   /* getrandom */
  case 157: return -EINVAL;                                                                     /* prctl */
  case 334: return -ENOSYS;                                                                     /* rseq: refused, libc goes on */
  case 60: case 231: host_exit(a & 255);                                                        /* exit, exit_group */
  }
  say("table: unknown call ", number); return -ENOSYS;
}
