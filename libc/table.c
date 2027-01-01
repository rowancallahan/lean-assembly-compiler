// SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/* See table.h. The FAT32 reader knows long and short names, and does not tell capitals from small letters (ASCII). A damaged volume stops the program. */
#include "table.h"
typedef unsigned char u8; typedef unsigned int u32; typedef unsigned long long u64;
enum { EEXIST = 17, ENOTEMPTY = 39, EPERM = 1, ENOENT = 2, EIO = 5, EBADF = 9, ECHILD = 10, EAGAIN = 11, EPIPE = 32, ENOMEM = 12, EACCES = 13, ENOSPC = 28, ERANGE = 34, ENAMETOOLONG = 36, ENOTDIR = 20, EISDIR = 21, EINVAL = 22, EMFILE = 24, ENOTTY = 25, ESPIPE = 29, EROFS = 30, ENOSYS = 38 };
#define NFD 32
enum { FREE, IN, OUT, ERR, FIL, TEXT, WRITE, DIR, SINK, PIPE_OUT, PIPE_IN, RANDOM, KEYS, SOCKET, MEM };
#define NPIPE 4
#define PIPE_SIZE 65536      /* TEXT: blocks read in order; WRITE: blocks written in order */
unsigned long lb_tp;                              /* the thread pointer of a rebuilt C library: ring 3 cannot set FS */
struct node { const u8 *mem; u32 cluster; long size; int dir, ino, mf; };      /* mf: a file in memory, its number + 1 */
struct open { int refs, kind; struct node n; long pos; u32 at, at_index;      /* at: the cluster number at_index of the file, as last found */
  u64 next, end; int zero, ended; long have, from; u8 b[512];               /* TEXT and WRITE: the blocks next .. end; zero: a byte 0 ends the text */
  long extra, flags; char path[256]; };                                                            /* DIR: its name from the root, for openat and fchdir; at and pos: the next entry */
struct iovec { u8 *base; long len; };
struct stat { u64 dev, ino, nlink; u32 mode, uid, gid, pad; u64 rdev; long size, blksize, blocks, times[6], unused[3]; };
_Static_assert(sizeof(struct stat) == 144, "as Linux on x86-64");
static struct table_setup S;
static struct open opens[NFD]; static struct open *fds[NFD];
static u8 pipe_bytes[NPIPE][PIPE_SIZE]; static struct { u64 put, taken; } pipes[NPIPE];      /* one program: what is written waits here for its own read */
#define PAGES (1L << 16)                          /* of at most 256 MiB for mmap */
static int told_no_clock; static long pending;      /* a byte of the keyboard that poll has taken and read has not; -1: none */
static struct { u32 mode[4]; u8 line, cc[19]; } tio; /* the screen's termios: kept, changes nothing yet */
static u32 mask = 022; static long brk_used; static u8 page_used[PAGES];
static struct { u32 spc, reserved, data, clusters, root; int ready; } V;
static u8 fat_block[512], data_block[512], copy_buf[4096]; static u64 fat_tag, data_tag;

static long length(const char *s) { long n = 0; while (s[n]) n++; return n; }
static void copy(void *to, const void *from, long n) { u8 *t = to; const u8 *f = from; while (n--) *t++ = *f++; }
static void zero(void *to, long n) { u8 *t = to; while (n--) *t++ = 0; }
static void say(const char *what, long n) {
  char b[24]; int i = 23; unsigned long u = n < 0 ? -(unsigned long)n : (unsigned long)n; b[i] = '\n';
  do b[--i] = '0' + u % 10; while (u /= 10);
  if (n < 0) b[--i] = '-';
  if (S.out) { S.out(what, length(what)); S.out(b + i, 24 - i); }      /* a program with a screen of its own: the system refuses to print */
  else { lb_host_write(2, what, length(what)); lb_host_write(2, b + i, 24 - i); }
}
#define must(c) ((c) ? (void)0 : (say("table: not true, line ", __LINE__), lb_host_exit(125)))

/* ---- FAT32, read only */
static long block(u64 b, u8 *to, u64 *tag) {          /* block b of the volume */
  if (b >= S.disk_count) { say("table: block outside of the volume ", b); lb_host_exit(125); }
  if (*tag == b + 1) return 0;
  long r = lb_host_read_block(S.disk_first + b, to); *tag = r ? 0 : b + 1; return r;
}
static u32 le2(const u8 *p) { return p[0] | p[1] << 8; }
static u32 le4(const u8 *p) { return le2(p) | (u32)le2(p + 2) << 16; }
static long mount(void) {
  if (V.ready) return 0;
  long r = block(0, data_block, &data_tag); if (r) return r;
  const u8 *b = data_block; if (!(le2(b + 510) == 0xAA55 && le2(b + 11) == 512 && b[13] && le2(b + 17) == 0 && le4(b + 36))) return -ENOENT;     /* no volume, so no such file */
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
#define NAME_MAX_BYTES 766                         /* 255 units of UTF-16 as UTF-8, and a 0 */
#define DIR_INO 0x40000000
static char entry_name[NAME_MAX_BYTES]; static u8 entry_short[13];
static void short_name(const u8 *e, char *to, int as_stored) {      /* 8.3 as text; byte 12 of the entry says which half is small */
  int n = 0;
  for (int i = 0; i < 11; i++) {
    if (e[i] == ' ') continue;
    if (i >= 8 && (i == 8 || e[i - 1] == ' ')) to[n++] = '.';
    u8 c = i == 0 && e[0] == 0x05 ? 0xE5 : e[i];
    if (!as_stored && (e[12] & (i < 8 ? 0x08 : 0x10)) && c >= 'A' && c <= 'Z') c += 32;
    must(c >= 32 && c != '/'); to[n++] = c;
  }
  to[n] = 0;
}
static void utf8(const unsigned short *u, int n, char *to) {
  for (int i = 0; i < n; i++) {
    u32 c = u[i];
    if (c >= 0xD800 && c < 0xE000) { must(c < 0xDC00 && i + 1 < n && u[i + 1] >= 0xDC00 && u[i + 1] < 0xE000); c = 0x10000 + ((c - 0xD800) << 10) + (u[++i] - 0xDC00); }
    must(c >= 32 && c != '/');
    if (c < 0x80) *to++ = c;
    else if (c < 0x800) { *to++ = 0xC0 | c >> 6; *to++ = 0x80 | (c & 63); }
    else if (c < 0x10000) { *to++ = 0xE0 | c >> 12; *to++ = 0x80 | (c >> 6 & 63); *to++ = 0x80 | (c & 63); }
    else { *to++ = 0xF0 | c >> 18; *to++ = 0x80 | (c >> 12 & 63); *to++ = 0x80 | (c >> 6 & 63); *to++ = 0x80 | (c & 63); }
  }
  *to = 0;
}
/* the next entry of a directory from (cluster, slot) on, which move past it: its name in entry_name (the long one if it has a sound one), the short one in entry_short.
   1: found; 0: the end; negative: errno */
static long next_entry(u32 *cluster, long *slot, struct node *out) {
  static unsigned short units[20 * 13]; int expect = 0, have = 0; u8 sum = 0;
  static const u8 place[13] = { 1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 28, 30 };
  for (u32 hops = 0; *cluster; hops++) {
    must(hops <= V.clusters && *cluster >= 2 && *cluster < V.clusters + 2);
    while (*slot < 16L * V.spc) {
      u64 b = V.data + (u64)(*cluster - 2) * V.spc + *slot / 16; long r = block(b, data_block, &data_tag); if (r) return r;
      const u8 *e = data_block + 32 * (*slot % 16); long here = (*slot)++;
      if (!e[0]) { *cluster = 0; return 0; }
      if (e[0] == 0xE5) { expect = have = 0; continue; }
      if ((e[11] & 0x3F) == 0x0F) {                  /* a piece of a long name, the last piece first */
        int k = e[0] & 0x1F;
        if (e[0] & 0x40) { must(k >= 1 && k <= 20); expect = k; have = 13 * k; sum = e[13]; }
        if (!expect || k != expect || e[13] != sum) { expect = have = 0; continue; }     /* left over from another system: not a name */
        for (int i = 0; i < 13; i++) units[13 * (k - 1) + i] = le2(e + place[i]);
        expect--; continue;
      }
      if (e[11] & 0x08) { expect = have = 0; continue; }          /* the volume's name */
      u8 s = 0; for (int i = 0; i < 11; i++) s = (u8)(((s & 1) << 7) + (s >> 1) + e[i]);
      short_name(e, (char *)entry_short, 1);
      if (have && !expect && s == sum) { int n = 0; while (n < have && units[n]) n++; must(n >= 1 && n <= 255); utf8(units, n, entry_name); }
      else short_name(e, entry_name, 0);
      out->mem = 0; out->mf = 0; out->dir = !!(e[11] & 0x10); out->size = out->dir ? 0 : le4(e + 28); out->cluster = le2(e + 26) | le2(e + 20) << 16;
      if (out->dir && !out->cluster) out->cluster = V.root;
      out->ino = out->dir ? DIR_INO + out->cluster : b * 16 + here % 16 + 100; return 1;
    }
    long r = next_cluster(*cluster, cluster); if (r) return r;
    *slot = 0;
  }
  return 0;
}
static int same_name(const char *a, const char *p, long n) {          /* FAT does not tell capitals from small letters; here only for ASCII */
  long i = 0; while (i < n && a[i] && upper(a[i]) == upper(p[i])) i++;
  return i == n && !a[i];
}
static long in_dir(u32 cluster, const char *p, long n, struct node *out) {
  long slot = 0;
  for (;;) {
    long r = next_entry(&cluster, &slot, out); if (r < 0) return r; if (!r) return -ENOENT;
    if (same_name(entry_name, p, n) || same_name((char *)entry_short, p, n)) return 0;
  }
}
#include "memfiles.c"
static long tidy(const char *p, char *to);
static long lookup_ro(const char *path, struct node *out);
/* is it a folder of the list, by the names below it? */
static int in_list(const char *full) { for (long i = 0; i < S.nfiles; i++) if (*full && mf_below(S.files[i].name, full)) return 1; return 0; }
/* does the name go through a file? then Linux says so, not "not there" */
static long through(const char *full) {
  char up[256];
  for (long i = 0; full[i]; i++) {
    if (full[i] != '/') continue;
    copy(up, full, i); up[i] = 0; struct mfile *f = mf_find(up); struct node n;
    if (f ? !f->dir : !lookup_ro(up, &n) && !n.dir) return -ENOTDIR;
  }
  return 0;
}
static long lookup(const char *path, struct node *out) {
  if (!S.mem || !path[0]) return lookup_ro(path, out);
  char full[256]; long r = tidy(path, full); if (r) return r; r = through(full); if (r) return r;
  struct mfile *f = mf_find(full);
  if (f) { *out = (struct node){ 0, 0, f->size, f->dir, 1000 + (int)(f - mf), (int)(f - mf) + 1 }; return 0; }
  r = lookup_ro(path, out); if (!r) return 0;
  if (!*full || in_list(full)) { *out = (struct node){ 0, 0, 0, 1, 999 }; return 0; }      /* the root without a volume, and the folders of the list */
  return r == -EACCES ? -ENOENT : r;
}
static long lookup_ro(const char *path, struct node *out) {
  if (!path[0]) return -ENOENT;
  const char *p = path; while (*p == '/' || (p[0] == '.' && p[1] == '/')) p += *p == '/' ? 1 : 2;
  for (long i = 0; i < S.nfiles; i++) {
    const char *a = S.files[i].name, *b = p; while (*a && *a == *b) a++, b++;
    if (!*a && !*b) { *out = (struct node){ S.files[i].data, 0, S.files[i].size, 0, i + 2 }; return 0; }
  }
  if (!S.disk_count) return S.nfiles ? -ENOENT : -EACCES;
  long r = mount(); if (r) return r;
  *out = (struct node){ 0, V.root, 0, 1, DIR_INO + V.root };
  while (*p) {
    long n = 0; while (p[n] && p[n] != '/') n++;
    if (!out->dir) return -ENOTDIR;
    int dots = (n == 1 && p[0] == '.') || (n == 2 && p[0] == '.' && p[1] == '.' && out->cluster == V.root);      /* the root has no such entries */
    if (!dots) { r = in_dir(out->cluster, p, n, out); if (r) return r; }
    p += n; while (*p == '/') { p++; if (!*p && !out->dir) return -ENOTDIR; }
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

/* ---- blocks in order: /rN, /block/N, /wN */
static long load(struct open *o) {                /* the next block into o->b; 0 at the end */
  o->from = o->have = 0; if (o->ended || o->next == o->end) return 0;
  long r = lb_host_read_block(o->next, o->b); if (r) return r;
  o->next++; while (o->have < 512 && !(o->zero && !o->b[o->have])) o->have++;
  o->ended = o->have < 512; return o->have;
}
static long text_read(struct open *o, u8 *to, long n) {
  long done = 0;
  while (done < n) {
    if (o->from == o->have) { long r = load(o); if (r < 0) return done ? done : r; if (!r) break; }
    long k = o->have - o->from; if (k > n - done) k = n - done;
    copy(to + done, o->b + o->from, k); o->from += k; done += k;
  }
  return done;
}
static long text_write(struct open *o, const u8 *from, long n) {
  long done = 0;
  while (done < n) {
    if (o->next == o->end) return done ? done : -ENOSPC;
    long k = 512 - o->have; if (k > n - done) k = n - done;
    copy(o->b + o->have, from + done, k); o->have += k;
    if (o->have == 512) { long r = lb_host_write_block(o->next, o->b); if (r) { o->have -= k; return done ? done : r; } o->next++; o->have = 0; }
    done += k;
  }
  return done;
}
static long text_end(struct open *o) {            /* the rest, a byte 0 behind a text if there is room, and flush */
  if (o->next < o->end && (o->have || o->zero)) { zero(o->b + o->have, 512 - o->have); long r = lb_host_write_block(o->next, o->b); if (r) return r; }
  return lb_host_flush();
}

/* ---- descriptors */
static int ends(u32 p, int kind) { for (int i = 0; i < NFD; i++) if (opens[i].refs && opens[i].kind == kind && opens[i].at == p) return 1; return 0; }
static struct open *get(long d) { return d >= 0 && d < NFD ? fds[d] : 0; }
static long free_fd(long from) { for (long d = from; d < NFD; d++) if (!fds[d]) return d; return -EMFILE; }
static long shut(long d) { struct open *o = fds[d]; fds[d] = 0; if (--o->refs) return 0; if (o->kind == MEM) { struct mfile *f = &mf[o->n.mf - 1]; if (!--f->opens && f->gone) mf_drop(f); return 0; } if (o->kind == SOCKET) return S.net(3, o->at, 0, 0, 0, 0, 0); return o->kind != WRITE ? 0 : text_end(o); }
static int number_in(const char *s, u64 *n) { if (!*s) return 0; for (*n = 0; *s; s++) { if (*s < '0' || *s > '9' || *n >> 59) return 0; *n = *n * 10 + (u64)(*s - '0'); } return 1; }
static const char *after(const char *s, const char *head) { while (*head) if (*s++ != *head++) return 0; return s; }
/* is path a name of blocks? then its first block, count, and whether a byte 0 ends it */
static int blocks_named(const char *path, int writing, u64 *first, u64 *count, int *text) {
  const char *s; u64 n;
  if ((s = after(path, writing ? "/w" : "/r")) && number_in(s, &n) && n < (u64)(writing ? S.nwrite : S.nread)) { const struct table_space *p = writing ? &S.write[n] : &S.read[n]; *first = p->first; *count = p->count; *text = 1; return 1; }
  if ((s = after(path, "/block/")) && number_in(s, &n)) { *first = n; *count = 1; *text = 0; return 1; }
  return 0;
}
static struct open *fresh(long d, int kind) {        /* there are as many as descriptors */
  struct open *o = opens; while (o->refs) o++;
  zero(o, sizeof *o); o->refs = 1; o->kind = kind; fds[d] = o; return o;
}
static char cwd[256];                             /* from the root, without a / in front; empty: the root */
static char joined[1024];
/* the name to look up: `path` as seen from the directory `dirfd` (-100: where we are) */
static long from_dir(int dirfd, const char *path, const char **out) {
  const char *base = cwd;
  if (path[0] == '/' || !path[0]) { *out = path; return 0; }
  if (dirfd != -100) { struct open *o = get(dirfd); if (!o) return -EBADF; if (o->kind != DIR) return -ENOTDIR; base = o->path; }
  if (!base[0]) { *out = path; return 0; }
  long a = length(base), b = length(path); if (a + b + 2 > (long)sizeof joined) return -ENAMETOOLONG;
  copy(joined, base, a); joined[a] = '/'; copy(joined + a + 1, path, b + 1); *out = joined; return 0;
}
/* `path` from the root with no `.`, `..` or empty part, in `to` */
static long tidy(const char *p, char *to) {
  long n = 0;
  while (*p) {
    long k = 0; while (p[k] && p[k] != '/') k++;
    if (k == 2 && p[0] == '.' && p[1] == '.') { while (n && to[--n] != '/') ; }
    else if (k && !(k == 1 && p[0] == '.')) { if (n + k + 2 > 256) return -ENAMETOOLONG; if (n) to[n++] = '/'; copy(to + n, p, k); n += k; }
    p += k; while (*p == '/') p++;
  }
  to[n] = 0; return 0;
}
/* is path a name of blocks, or of a text in them? then what access() says: it is there, and the right to it is the typed one. 1: not such a name */
static long block_access(const char *path, long mode) {
  u64 first, count; int text, r = blocks_named(path, 0, &first, &count, &text), w = blocks_named(path, 1, &first, &count, &text);
  if (!r && !w) return 1;
  int may_read = r, may_write = w;
  if (r && !text) { long i = 0; while (i < S.nread && !(first >= S.read[i].first && first - S.read[i].first < S.read[i].count)) i++; may_read = i < S.nread; }
  if (w && !text) { long i = 0; while (i < S.nwrite && !(first >= S.write[i].first && first - S.write[i].first < S.write[i].count)) i++; may_write = i < S.nwrite; }
  return ((mode & 4) && !may_read) || ((mode & 2) && !may_write) || (mode & 1) ? -EACCES : 0;
}
static long find(int dirfd, const char *path, struct node *out) { const char *p; long r = from_dir(dirfd, path, &p); return r ? r : lookup(p, out); }
/* nobody else runs: a read or a write that would wait would wait for ever. It is said, and refused */
static long pipe_read(struct open *o, u8 *to, long n) {
  u32 p = o->at; long k = 0; while (k < n && pipes[p].taken < pipes[p].put) to[k++] = pipe_bytes[p][pipes[p].taken++ % PIPE_SIZE];
  if (k || !n || !ends(p, PIPE_IN)) return k;
  say("table: a read from an empty pipe that only this program could fill ", p); return -EAGAIN;
}
static long pipe_write(struct open *o, const u8 *from, long n) {
  u32 p = o->at; if (!ends(p, PIPE_OUT)) return -EPIPE;
  long k = 0; while (k < n && pipes[p].put - pipes[p].taken < PIPE_SIZE) pipe_bytes[p][pipes[p].put++ % PIPE_SIZE] = from[k++];
  if (k || !n) return k;
  say("table: a write into a full pipe that only this program could empty ", p); return -EAGAIN;
}
static long do_pipe(int *to) {
  u32 p = 0; while (p < NPIPE && (ends(p, PIPE_OUT) || ends(p, PIPE_IN))) p++; if (p == NPIPE) return -EMFILE;
  long a = free_fd(0); if (a < 0) return a; struct open *r = fresh(a, PIPE_OUT); r->at = p; r->n.ino = 97;
  long b = free_fd(0); if (b < 0) { shut(a); return b; } struct open *w = fresh(b, PIPE_IN); w->at = p; w->n.ino = 97;
  pipes[p].put = pipes[p].taken = 0; to[0] = a; to[1] = b; return 0;
}
static long do_getdents(long d, u8 *to, long room) {
  struct open *o = get(d); if (!o) return -EBADF; if (o->kind != DIR) return -ENOTDIR;
  long done = 0;
  while (o->at) {
    u32 cluster = o->at; long slot = o->pos; struct node n; const char *name; int dots = 0;
    if (o->n.cluster == V.root && o->at_index < 2) { n = o->n; name = o->at_index ? ".." : "."; dots = 1; }      /* the root has none on the disk */
    else { long r = next_entry(&cluster, &slot, &n); if (r < 0) return done ? done : r; if (!r) { o->at = 0; break; } name = entry_name; }
    long len = length(name), size = (19 + len + 1 + 7) & ~7L;
    if (done + size > room) return done ? done : -EINVAL;
    zero(to + done, size); *(u64 *)(to + done) = n.ino; *(u64 *)(to + done + 8) = done + size; *(unsigned short *)(to + done + 16) = size; to[done + 18] = n.dir ? 4 : 8; copy(to + done + 19, name, len);
    done += size; if (dots) o->at_index++; else { o->at = cluster; o->pos = slot; }
  }
  if (S.mem && !o->at) {      /* behind the volume's: "." and ".." if there is none, the files in memory, the built-in ones of this folder */
    for (; o->extra < 2 + MF_NODES + S.nfiles; o->extra++) {
      const char *name = 0; int dir = 0; long ino = o->n.ino, i = o->extra - 2;
      if (o->extra < 2) { if (!o->n.cluster) name = o->extra ? ".." : ".", dir = 1; }
      else if (i < MF_NODES) { const char *rest = mf[i].used && !mf[i].gone ? mf_below(mf[i].name, o->path) : 0; if (rest) { long k = 0; while (rest[k] && rest[k] != '/') k++; if (!rest[k]) name = rest, dir = mf[i].dir, ino = 1000 + i; } }
      else { const char *rest = mf_below(S.files[i - MF_NODES].name, o->path); if (rest) { long k = 0; while (rest[k] && rest[k] != '/') k++; if (!rest[k]) name = rest, ino = i - MF_NODES + 2; } }
      if (!name) continue;
      long len = length(name), size = (19 + len + 1 + 7) & ~7L;
      if (done + size > room) return done ? done : -EINVAL;
      zero(to + done, size); *(u64 *)(to + done) = ino; *(u64 *)(to + done + 8) = done + size; *(unsigned short *)(to + done + 16) = size; to[done + 18] = dir ? 4 : 8; copy(to + done + 19, name, len); done += size;
    }
  }
  return done;
}
static long do_chdir(const char *path) {
  struct node n; long r = find(-100, path, &n); if (r) return r; if (!n.dir) return -ENOTDIR;
  const char *p; r = from_dir(-100, path, &p); if (r) return r;
  char to[256]; r = tidy(p, to); if (r) return r; copy(cwd, to, 256); return 0;
}
/* a name for writing or making, as it stands in the tree; 0 and what is there */
static long mf_full(int dirfd, const char *path, char *full) { const char *p; long r = from_dir(dirfd, path, &p); if (r) return r; if (!*p) return -ENOENT; r = tidy(p, full); return r ? r : through(full); }
static int ro_there(const char *full) { struct node n; return !*full || in_list(full) || !lookup_ro(full, &n); }
static long mf_parent(const char *full) {      /* the folder that is to hold it must be there */
  char up[256]; long n = length(full); while (n && full[n - 1] != '/') n--; copy(up, full, n); up[n ? n - 1 : 0] = 0;
  struct node d; long r = *up ? lookup(up, &d) : 0; return r ? r : *up && !d.dir ? -ENOTDIR : 0;
}
/* -1000: not for the files in memory */
static long mf_open(int dirfd, const char *path, long flags) {
  u64 first, count; int text, writing = !!(flags & 3);
  if (blocks_named(path, writing, &first, &count, &text) || blocks_named(path, 0, &first, &count, &text)) return -1000;
  char full[256]; long r = mf_full(dirfd, path, full); if (r) return r;
  struct mfile *f = mf_find(full);
  if (!f) {
    if (ro_there(full)) return -1000;      /* it stands among what can only be read */
    if (!(flags & 0100)) return -ENOENT;
    r = mf_parent(full); if (r) return r;
    r = mf_make(full, 0, &f); if (r) return r;
  } else if ((flags & 0300) == 0300) return -EEXIST;
  if (f->dir) return writing ? -EISDIR : -1000;
  if (flags & 0200000) return -ENOTDIR;
  long d = free_fd(0); if (d < 0) return d;
  if ((flags & 01000) && writing) mf_cut(f, 0);
  struct open *o = fresh(d, MEM); o->n = (struct node){ 0, 0, 0, 0, 1000 + (int)(f - mf), (int)(f - mf) + 1 }; o->flags = flags; f->opens++; return d;
}
static long mf_unlink(int dirfd, const char *path, int folder) {
  char full[256]; long r = mf_full(dirfd, path, full); if (r) return r;
  struct mfile *f = mf_find(full); if (!f) return ro_there(full) ? -EROFS : -ENOENT;
  if (folder) { if (!f->dir) return -ENOTDIR; for (int i = 0; i < MF_NODES; i++) if (mf[i].used && !mf[i].gone && mf_below(mf[i].name, full)) return -ENOTEMPTY; }
  else if (f->dir) return -EISDIR;
  mf_drop(f); return 0;
}
static long mf_mkdir(int dirfd, const char *path) {
  char full[256]; long r = mf_full(dirfd, path, full); if (r) return r;
  if (mf_find(full) || ro_there(full)) return -EEXIST;
  r = mf_parent(full); if (r) return r;
  struct mfile *f; return mf_make(full, 1, &f);
}
static long mf_rename(int from_fd, const char *from, int to_fd, const char *to, long no_replace) {
  char a[256], b[256]; long r = mf_full(from_fd, from, a); if (r) return r; r = mf_parent(a); if (r) return r;      /* the two folders first, as Linux */
  r = mf_full(to_fd, to, b); if (r) return r; r = mf_parent(b); if (r) return r;
  struct mfile *f = mf_find(a), *g = mf_find(b); if (!f) return ro_there(a) ? -EROFS : -ENOENT;
  if (!g && ro_there(b)) return -EROFS;
  if (f == g) return 0;
  if (f->dir && mf_below(b, a)) return -EINVAL;
  if (*b && mf_below(a, b)) return -ENOTEMPTY;      /* onto a folder that holds it */
  r = mf_parent(b); if (r) return r;
  if (g) {
    if (no_replace) return -EEXIST;
    if (g->dir != f->dir) return g->dir ? -EISDIR : -ENOTDIR;
    if (g->dir) for (int i = 0; i < MF_NODES; i++) if (mf[i].used && !mf[i].gone && mf_below(mf[i].name, b)) return -ENOTEMPTY;
  }
  long la = length(a), lb = length(b); if (lb >= MF_NAME) return -ENAMETOOLONG;
  for (int i = 0; i < MF_NODES; i++) { const char *rest; if (mf[i].used && !mf[i].gone && (rest = mf_below(mf[i].name, a)) && lb + 1 + length(rest) >= MF_NAME) return -ENAMETOOLONG; }
  if (g) mf_drop(g);
  for (int i = 0; i < MF_NODES; i++) {      /* what is in a folder goes with it */
    const char *rest; if (!mf[i].used || mf[i].gone || !(rest = mf_below(mf[i].name, a))) continue;
    char moved[256]; copy(moved, b, lb); moved[lb] = '/'; copy(moved + lb + 1, mf[i].name + la + 1, length(mf[i].name + la + 1) + 1); copy(mf[i].name, moved, length(moved) + 1);
  }
  copy(f->name, b, lb + 1); return 0;
}
static long do_open(int dirfd, const char *path, long flags) {
  int writing = !!(flags & 3), text; u64 first, count;
  if (!path) return -14;      /* EFAULT, as Linux: busybox vi with no file name opens it */
  if (after(path, "/dev/null") && !path[9]) { long d = free_fd(0); if (d < 0) return d; fresh(d, SINK)->n.ino = 2; return d; }      /* nothing to read, all that is written is gone */
  if ((after(path, "/dev/urandom") && !path[12]) || (after(path, "/dev/random") && !path[11])) { long d = free_fd(0); if (d < 0) return d; fresh(d, RANDOM)->n.ino = 3; return d; }      /* no file behind them; what is written is dropped */
  if (S.mem) { long r = mf_open(dirfd, path, flags); if (r != -1000) return r; }
  if ((flags & 3) == 2 || (!writing && (flags & 01100))) return -EROFS;          /* both ways; O_CREAT, O_TRUNC without writing */
  long d = free_fd(0); if (d < 0) return d;
  if (blocks_named(path, writing, &first, &count, &text)) {
    if (writing && !text) { long i = 0; while (i < S.nwrite && !(first >= S.write[i].first && first - S.write[i].first < S.write[i].count)) i++; if (i == S.nwrite) return -EACCES; }     /* the system refuses the write anyway; said at once */
    if (writing && (flags & 02000)) { say("table: no appending, flags ", flags); return -EINVAL; }
    struct open *o = fresh(d, writing ? WRITE : TEXT); o->next = first; o->end = first + count; o->zero = text; o->n.ino = 97;
    if (!writing) { long r = load(o); if (r < 0) { shut(d); return r; } }        /* no right: seen at once */
    return d; }
  const char *full; long r = from_dir(dirfd, path, &full); if (r) return r;
  struct node n; r = lookup(full, &n); if (writing) return -EROFS; if (r) return r;
  if ((flags & 0200000) && !n.dir) return -ENOTDIR;                              /* O_DIRECTORY */
  if (!n.dir) { fresh(d, FIL)->n = n; return d; }
  char own[256]; r = tidy(full, own); if (r) return r;
  struct open *o = fresh(d, DIR); o->n = n; o->at = n.cluster; copy(o->path, own, 256); return d;
}
static long stdin_r0(struct open *o) {               /* standard input with no list: the text of /r0, or of /r1 if the first space of r: is a volume */
  long r = block(0, data_block, &data_tag); if (r) return r;
  int n = le2(data_block + 510) == 0xAA55 && le2(data_block + 11) == 512;
  if (n >= S.nread) { say("table: standard input: r: has a volume and no text ", 0); return -EBADF; }
  o->kind = TEXT; o->next = S.read[n].first; o->end = o->next + S.read[n].count; o->zero = 1; o->have = o->from = 0; o->ended = 0; o->n = (struct node){ 0, 0, 0, 0, 97 }; return 0;
}
static long do_read(long d, u8 *to, long n, long at) {               /* at -1: at the position, which moves */
  struct open *o = get(d); if (!o || o->kind == OUT || o->kind == ERR || o->kind == WRITE) return -EBADF;
  if (n < 0) return -EINVAL;
  if (o->kind == DIR) return -EISDIR;
  if (o->kind == SINK) return 0;
  if (o->kind == RANDOM) return lb_host_random(to, n);
  if (o->kind == PIPE_IN) return -EBADF;
  if (o->kind == MEM) { if ((o->flags & 3) == 1) return -EBADF; long r = mf_read(&mf[o->n.mf - 1], to, n, at < 0 ? o->pos : at); if (at < 0 && r > 0) o->pos += r; return r; }
  if (o->kind == SOCKET) return at >= 0 ? -ESPIPE : S.net(0, o->at, (long)to, n, 0, 0, 0);
  if (o->kind == KEYS) {
    if (at >= 0) return -ESPIPE;
    if (tio.mode[3] & 2) { say("table: a read of the keyboard by lines is not there, lflag ", tio.mode[3]); return -EINVAL; }      /* ICANON */
    if (!n) return 0;
    long k = pending >= 0 ? pending : S.key(-1); must(k >= 0 && k < 256); pending = -1; *to = k; return 1; }
  if (o->kind == PIPE_OUT) return at >= 0 ? -ESPIPE : pipe_read(o, to, n);
  if (o->kind == IN && !S.in && S.nread) { long r = stdin_r0(o); if (r) return r; }
  if (o->kind == TEXT) return at >= 0 ? -ESPIPE : text_read(o, to, n);
  long r = file_read(o, to, n, at < 0 ? o->pos : at); if (at < 0 && r > 0) o->pos += r; return r;
}
static long do_write(long d, const u8 *from, long n) {
  struct open *m = get(d); if (m && m->kind == MEM) { if (!(m->flags & 3)) return -EBADF; struct mfile *f = &mf[m->n.mf - 1]; if (m->flags & 02000) m->pos = f->size; long r = mf_write(f, from, n, m->pos); if (r > 0) m->pos += r; return r; }
  struct open *s = get(d); if (s && s->kind == SOCKET) return S.net(1, s->at, (long)from, n, 0, 0, 0);
  struct open *o = get(d); if (!o || (o->kind != OUT && o->kind != ERR && o->kind != WRITE && o->kind != SINK && o->kind != PIPE_IN && o->kind != RANDOM)) return -EBADF;
  if (n < 0) return -EINVAL;
  if (o->kind == SINK || o->kind == RANDOM) return n;
  if (o->kind == PIPE_IN) return pipe_write(o, from, n);
  if (o->kind == WRITE) return text_write(o, from, n);
  if (S.out && (tio.mode[1] & 5) == 5) {      /* OPOST, ONLCR: a terminal of Linux makes of a line feed a return and a line feed */
    long a = 0; for (long i = 0; i < n; i++) if (from[i] == '\n') { if (i > a) S.out(from + a, i - a); S.out("\r\n", 2); a = i + 1; }
    if (n > a) S.out(from + a, n - a); return n; }
  return !n ? 0 : S.out ? S.out(from, n) : lb_host_write(o->kind == OUT ? 1 : 2, from, n);
}
static long do_stat(const struct node *n, int tty, struct stat *s) {
  zero(s, sizeof *s); s->dev = 1; s->nlink = 1; s->blksize = 4096;
  int stream = !n->mem && !n->cluster && !n->dir && n->ino == 97;      /* blocks in order: a pipe, its length is not known */
  s->mode = tty ? 020620 : stream ? 010600 : n->dir ? 040555 : 0100444; s->ino = tty ? 1 : n->ino;
  if (n->mf) { s->size = mf[n->mf - 1].size; s->blocks = (s->size + 511) / 512; s->mode = n->dir ? 040755 : 0100644; return 0; }
  if (!tty && !stream) { s->size = n->size; s->blocks = (n->size + 511) / 512; }
  return 0;
}
static long stat_fd(long d, struct stat *s) { struct open *o = get(d); if (!o) return -EBADF; long r = do_stat(&o->n, o->kind == OUT || o->kind == ERR || o->kind == SINK || o->kind == RANDOM || o->kind == KEYS, s); if (o->kind == SINK) s->ino = 2; if (o->kind == RANDOM) s->ino = 3; return r; }      /* /dev/null: a device of letters */
static long do_mmap(long at, long len, long prot, long flags, long d, long off) {
  if ((flags & 0x10) && !prot && S.brk && (u8 *)at >= S.brk && (u8 *)at + len <= S.brk + S.brk_len) return at;      /* musl's guard page where brk begins: no memory can be taken away here */
  if (flags & 0x10) { say("table: mmap at a chosen address ", at); return -EINVAL; }     /* without MAP_FIXED `at` is a wish */
  if (len <= 0) return -EINVAL;
  if (prot & 4) return -EACCES;                                      /* no memory that can be run */
  long pages = S.map_len / 4096 < PAGES ? S.map_len / 4096 : PAGES; if (len > pages * 4096) return -ENOMEM;
  long n = (len + 4095) / 4096, first = 0, run = 0;
  while (run < n) { if (first + run >= pages) return -ENOMEM; if (page_used[first + run]) { first += run + 1; run = 0; } else run++; }
  u8 *to = S.map + first * 4096;
  if (!(flags & 0x20)) {                                             /* a file: a private copy */
    if ((flags & 1) && (prot & 2)) return -EACCES;
    long r = do_read(d, to, len, off); if (r < 0) return r;
  }
  for (long i = 0; i < n; i++) page_used[first + i] = 1;
  return (long)to;
}
static long do_munmap(long at, long len) {                           /* the pages become zero again and may be given out again */
  long from = at - (long)S.map, pages = S.map_len / 4096 < PAGES ? S.map_len / 4096 : PAGES;
  if (from < 0 || from % 4096 || len <= 0 || len > pages * 4096 - from) { say("table: munmap of what was not given ", at); return -EINVAL; }
  for (long i = from / 4096; i < (from + len + 4095) / 4096; i++) if (page_used[i]) { zero(S.map + i * 4096, 4096); page_used[i] = 0; }
  return 0;
}

void lb_table_init(const struct table_setup *s) {
  S = *s; brk_used = 0; cwd[0] = 0; told_no_clock = 0; lb_tp = 0; pending = -1; zero(&tio, sizeof tio); tio.mode[0] = 0x500; tio.mode[1] = 5; tio.mode[2] = 0xbf; tio.mode[3] = 0x8a3b; tio.cc[0] = 3; tio.cc[2] = 127; tio.cc[6] = 1; zero(page_used, sizeof page_used); V.ready = 0; fat_tag = data_tag = 0;
  mf_init(); mf_keep_check();
  for (int d = 0; d < NFD; d++) { fds[d] = 0; opens[d].refs = 0; }
  for (int d = 0; d < 3; d++) { zero(&opens[d], sizeof opens[d]); opens[d].refs = 1; opens[d].kind = d + IN; opens[d].n.ino = 1; fds[d] = &opens[d]; }
  if (S.key) opens[0].kind = KEYS;
  opens[0].n = (struct node){ S.in, 0, S.in_size, 0, 98 }; if (!S.in) { must(!S.in_size); if (S.nread) opens[0].n.ino = 97; }      /* the text of /r0: its length is not known */
}

/* ---- waiting: files never keep anybody waiting; a pipe, a socket and the keyboard may */
struct waited { int fd; short events, revents; };
static long poll_now(struct waited *f, long n) {
  long ready = 0;
  for (long i = 0; i < n; i++) {
    f[i].revents = 0; if (f[i].fd < 0) continue;
    struct open *o = get(f[i].fd);
    if (!o) f[i].revents = 0x20;                                                                /* POLLNVAL */
    else { f[i].revents = f[i].events & 5;                                                       /* POLLIN, POLLOUT */
      if (o->kind == KEYS && pending < 0) f[i].revents &= ~1;
      if (o->kind == SOCKET) f[i].revents = S.net(7, o->at, f[i].events, 0, 0, 0, 0);
      if (o->kind == PIPE_OUT && pipes[o->at].taken == pipes[o->at].put) { f[i].revents &= ~1; if (!ends(o->at, PIPE_IN)) f[i].revents |= 0x10; }      /* POLLHUP */ }
    if (f[i].revents) ready++;
  }
  return ready;
}
static long do_poll(struct waited *f, long n, long ms, long number) {      /* ms < 0: for ever */
  for (;;) {
    long ready = poll_now(f, n); if (ready || !ms) return ready;
    long nsock = 0; int keys = 0; struct waited *first = 0; struct open *sock = 0;
    for (long i = 0; i < n; i++) { struct open *o = f[i].fd < 0 ? 0 : get(f[i].fd); if (!o) continue;
      if (o->kind == SOCKET) { if (!nsock++) { first = &f[i]; sock = o; } }
      if (o->kind == KEYS && (f[i].events & 1)) keys = 1; }
    if (!nsock && !keys && !n && ms > 0 && !S.net) { say("table: no clock to wait with, call ", number); return -ENOSYS; }      /* a sleep must not end at once without a word */
    if (!nsock && !keys) { if (ms < 0 && n) { say("table: waiting for what only this program could bring, call ", number); return -EAGAIN; } return 0; }
    long slice = (nsock > 1 || (nsock && keys)) && (ms < 0 || ms > 50) ? 50 : ms;      /* more than one thing: in turns of 50 ms */
    if (nsock) { S.net(7, sock->at, first->events, slice, 0, 0, 0); if (keys && pending < 0) pending = S.key(0); }
    else pending = S.key(slice);
    if (ms >= 0) { ms -= slice; if (ms <= 0) return poll_now(f, n); }
  }
}
static long do_select(long n, u64 *in, u64 *out, u64 *other, long ms) {
  struct waited f[NFD]; long k = 0; if (n < 0) return -EINVAL;
  for (long d = 0; d < n; d++) {
    int r = in && in[d / 64] >> d % 64 & 1, w = out && out[d / 64] >> d % 64 & 1, x = other && other[d / 64] >> d % 64 & 1; if (!r && !w && !x) continue;
    if (d >= NFD || !get(d)) return -EBADF;
    f[k++] = (struct waited){ d, (r ? 1 : 0) | (w ? 4 : 0), 0 };
  }
  long r = do_poll(f, k, ms, 23); if (r < 0) return r;
  for (long i = 0; i < (n + 63) / 64; i++) { if (in) in[i] = 0; if (out) out[i] = 0; if (other) other[i] = 0; }
  long bits = 0;
  for (long i = 0; i < k; i++) { long d = f[i].fd; u64 bit = 1ull << d % 64;
    if ((f[i].events & 1) && (f[i].revents & 0x19)) { in[d / 64] |= bit; bits++; }
    if ((f[i].events & 4) && (f[i].revents & 0x0c)) { out[d / 64] |= bit; bits++; } }
  return bits;
}

long lb_answer(long number, long a, long b, long c, long d, long e, long f) {
  switch (S.net ? number : -1) {      /* with a network: sockets, a clock that counts the waits, the alarm */
  case 41: {                                                                                    /* socket */
    long d = free_fd(0); if (d < 0) return d; long h = S.net(41, a, b, c, 0, 0, 0); if (h < 0) return h; struct open *o = fresh(d, SOCKET); o->at = h; o->n.ino = 97; return d; }
  case 42: case 44: case 45: case 47: case 49: case 51: case 54: case 55: {                              /* connect, sendto, recvfrom, recvmsg, bind, getsockname, setsockopt, getsockopt */
    struct open *o = get(a); if (!o) return -EBADF; if (o->kind != SOCKET) return -88; return S.net(number, o->at, b, c, d, e, f); }
  case 228: case 38: return S.net(number, a, b, c, 0, 0, 0);                                    /* clock_gettime, setitimer */
  case 13: return S.net(13, a, b, c, d, 0, 0);                                                  /* rt_sigaction: the alarm is kept there */
  }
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
  case 2: return do_open(-100, (char *)a, b);                                                         /* open */
  case 257: return do_open(a, (char *)b, c);   /* openat */
  case 3: if (!get(a)) return -EBADF; return shut(a);                                        /* close */
  case 32: case 33: case 292: {                                                                 /* dup, dup2, dup3 */
    if (!get(a)) return -EBADF;
    long to = number == 32 ? free_fd(0) : b; if (to < 0 || to >= NFD) return number == 32 ? to : -EBADF;
    if (to == a) return number == 292 ? -EINVAL : to;
    struct open *o = get(a); o->refs++; if (fds[to]) { long r = shut(to); if (r) { o->refs--; return r; } } fds[to] = o; return to; }
  case 8: {                                                                                     /* lseek */
    struct open *o = get(a); if (!o) return -EBADF;
    if (o->kind == DIR) { if (b || c) return -EINVAL; o->extra = 0; o->at = o->n.cluster; o->at_index = 0; o->pos = 0; return 0; }      /* only back to the start */
    if (o->kind != FIL && o->kind != MEM) return -ESPIPE;
    long p = c == 0 ? b : c == 1 ? o->pos + b : c == 2 ? (o->kind == MEM ? mf[o->n.mf - 1].size : o->n.size) + b : -1;
    return p < 0 ? -EINVAL : (o->pos = p); }
  case 5: return stat_fd(a, (void *)b);                                                         /* fstat */
  case 4: case 6: case 262: {                                                                   /* stat, lstat, newfstatat */
    const char *p = (char *)(number == 262 ? b : a); struct stat *s = (void *)(number == 262 ? c : b);
    if (number == 262 && !p[0] && (d & 0x1000)) return stat_fd(a, s);
    { u64 first, count; int text; if (blocks_named(p, 0, &first, &count, &text)) { struct node blocks = { 0, 0, 0, 0, 97 }; return do_stat(&blocks, 0, s); } }      /* known also without the right to read it */
    struct node n; long r = find(number == 262 ? (int)a : -100, p, &n); return r ? r : do_stat(&n, 0, s); }
  case 217: return do_getdents(a, (u8 *)b, c);                                                  /* getdents64 */
  case 80: return do_chdir((char *)a);                                                          /* chdir */
  case 81: { struct open *o = get(a); if (!o) return -EBADF; if (o->kind != DIR) return -ENOTDIR; copy(cwd, o->path, 256); return 0; }      /* fchdir */
  case 79: { long n = length(cwd); if (n + 2 > b) return -ERANGE; *(char *)a = '/'; copy((char *)a + 1, cwd, n + 1); return n + 2; }        /* getcwd */
  case 228: case 96: case 201:                                                                  /* clock_gettime, gettimeofday, time: there is no clock */
    if (!told_no_clock) { say("table: there is no clock, call ", number); told_no_clock = 1; }
    { long *t = (long *)(number == 228 ? b : a); if (t) { t[0] = 0; if (number != 201) t[1] = 0; } }      /* a C library's time() does not look at the answer: 0, not what lay there */
    return -EPERM;
  case 72: {                                                                                    /* fcntl */
    struct open *o = get(a); if (!o) return -EBADF;
    if (o->kind == SOCKET && (b == 3 || b == 4)) return S.net(72, o->at, b, c, 0, 0, 0);      /* not waiting */
    if (b == 0 || b == 1030) { long to = free_fd(c); if (to < 0) return to; o->refs++; fds[to] = o; return to; }     /* F_DUPFD */
    if (b == 1 || b == 2) return 0;
    if (b == 3 && o->kind == MEM) return o->flags;
    if (b == 3) return o->kind == SINK ? 2 : o->kind == OUT || o->kind == ERR || o->kind == WRITE || o->kind == PIPE_IN;
    if (b == 4 && !(c & ~(long)(3 | 02000 | 04000 | 0100000))) return 0;      /* F_SETFL: appending and not waiting are all the same here */
    say("table: unknown fcntl ", b); return -EINVAL; }
  case 16: {                                                                                    /* ioctl: the screen's size and termios */
    struct open *o = get(a); if (!o) return -EBADF;
    if (o->kind != KEYS && (!S.tty || (o->kind != OUT && o->kind != ERR))) return -ENOTTY;
    if (b == 0x5413) { unsigned short *w = (void *)c; w[0] = S.rows ? S.rows : 25; w[1] = S.cols ? S.cols : 80; w[2] = w[3] = 0; return 0; }
    u8 *kept = (u8 *)&tio, *given = (u8 *)c;
    if (b == 0x5401) { for (int i = 0; i < 36; i++) given[i] = kept[i]; return 0; }                 /* TCGETS: Linux's 36 bytes */
    if (b >= 0x5402 && b <= 0x5404) { for (int i = 0; i < 36; i++) kept[i] = given[i]; return 0; }  /* TCSETS */
    return -ENOTTY; }
  case 12: {                                                                                    /* brk */
    long to = a - (long)S.brk;
    if (a && to >= 0 && to <= S.brk_len) { if (to < brk_used) zero(S.brk + to, brk_used - to); brk_used = to; }
    return (long)S.brk + brk_used; }
  case 9: return do_mmap(a, b, c, d, e, f);                                                     /* mmap */
  case 11: return do_munmap(a, b);                                                              /* munmap */
  case 28: return 0;                                                                            /* madvise */
  case 27: return -ENOSYS;                                                                      /* mincore: refused */
  case 131: case 221: return 0;                                                                 /* sigaltstack, fadvise: no signal comes, nothing to advise */
  case 63: {                                                                                    /* uname: six names of 65 bytes */
    static const char *const name[6] = { "Linux", "leanbox", "0", "LeanBox", "x86_64", "" };
    zero((void *)a, 6 * 65); for (int i = 0; i < 6; i++) copy((char *)a + 65 * i, name[i], length(name[i])); return 0; }
  case 110: return 0;                                                                           /* getppid: there is no parent */
  case 95: { long old = mask; mask = a & 0777; return old; }                                   /* umask: nothing is made, so only kept */
  case 61: return -ECHILD;                                                                      /* wait4: there are no children */
  case 115: return 0;                                                                           /* getgroups: none */
  case 204: if (b < 8) return -EINVAL; zero((void *)c, 8); *(u8 *)c = 1; return 8;              /* sched_getaffinity: one processor */
  case 82: return S.mem ? mf_rename(-100, (char *)a, -100, (char *)b, 0) : -EROFS;
  case 264: return S.mem ? mf_rename(a, (char *)b, c, (char *)d, 0) : -EROFS;
  case 316: return S.mem && !(e & ~1L) ? mf_rename(a, (char *)b, c, (char *)d, e & 1) : -EROFS;
  case 83: return S.mem ? mf_mkdir(-100, (char *)a) : -EROFS;
  case 258: return S.mem ? mf_mkdir(a, (char *)b) : -EROFS;
  case 84: return S.mem ? mf_unlink(-100, (char *)a, 1) : -EROFS;
  case 87: return S.mem ? mf_unlink(-100, (char *)a, 0) : -EROFS;
  case 263: return S.mem ? mf_unlink(a, (char *)b, !!(c & 0x200)) : -EROFS;
  case 18: { struct open *o = get(a); if (!o || o->kind != MEM || !(o->flags & 3)) return -EBADF; return mf_write(&mf[o->n.mf - 1], (u8 *)b, c, d); }      /* pwrite64 */
  case 77: { struct open *o = get(a); if (!o || o->kind != MEM || !(o->flags & 3)) return -EINVAL; return mf_resize(&mf[o->n.mf - 1], b); }                   /* ftruncate */
  case 76: { struct node n; long r = find(-100, (char *)a, &n); return r ? r : !n.mf || n.dir ? -EROFS : mf_resize(&mf[n.mf - 1], b); }                       /* truncate */
  case 74: case 75: case 90: case 91: case 280: if (!S.mem) { say("table: unknown call ", number); return -ENOSYS; } return 0;      /* fsync, chmod, times: nothing to keep */
                                  /* rename, mkdir, rmdir, unlink, unlinkat */
  case 22: case 293: return do_pipe((int *)a);                                                   /* pipe, pipe2 */
  case 7: case 271: {                                                                          /* poll, ppoll */
    const long *t = (const long *)c; return do_poll((struct waited *)a, b, number == 7 ? (int)c : t ? t[0] * 1000 + t[1] / 1000000 : -1, number); }
  case 23: {                                                                                   /* select: the same wait, the sets as a list */
    const long *t = (const long *)e; return do_select(a, (u64 *)b, (u64 *)c, (u64 *)d, t ? t[0] * 1000 + t[1] / 1000 : -1); }
  case 25:                                                                                     /* mremap: refused, a C library then copies */
    if (!d) return (u8 *)a >= S.stack && (u8 *)a < S.stack + S.stack_len ? -ENOMEM : -14;      /* musl's question for the size of its stack: ENOMEM while there is stack, then EFAULT. Always ENOMEM: it asks for ever */
    return -ENOMEM;
  case 13: case 14: return 0;                                                                   /* rt_sigaction, rt_sigprocmask: no signal ever comes */
  case 205: lb_tp = a; return 0;                                                                /* set_thread_area, only from a rebuilt C library */
  case 269: case 439: { long k = block_access((char *)b, c); if (k <= 0) return k; struct node n; long r = find(a, (char *)b, &n); return r ? r : (c & 2) && !n.mf ? -EROFS : 0; }   /* faccessat */
  case 89: { struct node n; long r = lookup((char *)a, &n); return r ? r : -EINVAL; }             /* readlink: there are no links */
  case 21: { long k = block_access((char *)a, b); if (k <= 0) return k; struct node n; long r = find(-100, (char *)a, &n); return r ? r : b & 2 ? -EROFS : 0; }   /* access */
  case 10: return c & 4 ? -EACCES : 0;                                                          /* mprotect: a pretence, nothing becomes read only */
  case 158: return a == 0x1002 ? lb_host_set_fs(b) : -EINVAL;                                      /* arch_prctl: ARCH_SET_FS */
  case 218: case 39: case 186: return 1;                                                        /* set_tid_address, getpid, gettid */
  case 273: return 0;                                                                           /* set_robust_list */
  case 102: case 104: case 107: case 108: return 0;                                             /* getuid .. getegid */
  case 302: if (a || c || b != 3) return -EPERM; if (d) ((long *)d)[0] = ((long *)d)[1] = 1 << 20; return 0;   /* prlimit64: the stack's size */
  case 267: { struct node n; long r = find(a, (char *)b, &n); return r ? r : -EINVAL; }          /* readlinkat */
  case 318: return b < 0 ? -EINVAL : lb_host_random((void *)a, b);                                /* getrandom */
  case 157: return -EINVAL;                                                                     /* prctl */
  case 334: return -ENOSYS;                                                                     /* rseq: refused, libc goes on */
  case 60: case 231:                                                                          /* exit, exit_group: what was written gets its end */
    for (long i = 0; i < NFD; i++) if (fds[i]) { long r = shut(i); if (r) { say("table: the end of a written text is lost ", r); lb_host_exit(125); } }
    { int status = a & 255; for (int i = 0; i < S.nkeep; i++) if (!mf_keep(S.keep[i]) && !status) status = 1;
      lb_host_exit(status); }                                                     /* exit, exit_group */
  }
  say("table: unknown call ", number); return -ENOSYS;
}
