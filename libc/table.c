/* SPDX-License-Identifier: GPL-2.0-only
   The answers to Linux's requests, out of LeanBox's six. Untrusted: it lies in the box with the program. A first trial: files are read only.
   Names: /rN is the text in the Nth space of r: , up to the first byte 0; /block/N is block N of the disk, if it may be read. Standard input is /r0, or empty. */
#include "guest.h"
enum { N_read = 0, N_write = 1, N_open = 2, N_close = 3, N_fstat = 5, N_lseek = 8, N_mmap = 9, N_mprotect = 10, N_munmap = 11, N_brk = 12, N_ioctl = 16, N_readv = 19, N_writev = 20, N_madvise = 28, N_fcntl = 72, N_exit = 60, N_set_thread_area = 205, N_set_tid_address = 218, N_exit_group = 231 };
enum { NOENT = -2, BADF = -9, NOMEM = -12, NOTTY = -25, NFILE = -24, ROFS = -30, SPIPE = -29, INVAL = -22 };
uintptr_t lb_tp;                                   /* musl's thread pointer: a variable, since ring 3 cannot set FS */
typedef struct { const void *p; size_t n; } Part;
static struct File { int open, text, ended; uint64_t at, end; size_t have, from; unsigned char b[512]; } file[16];
static size_t used;                                /* of the 16 MiB at OUTPUT */
static int number(const char *s, uint64_t *n) { if (!*s) return 0; for (*n = 0; *s; s++) { if (*s < '0' || *s > '9') return 0; *n = *n * 10 + (uint64_t)(*s - '0'); } return 1; }
static int64_t load(struct File *f) {              /* the next block into f->b; 0 at the end */
  f->from = f->have = 0; if (f->ended || f->at == f->end) return 0;
  int64_t r = read_block(f->at, f->b); if (r != YES) return r;
  f->at++; while (f->have < 512 && !(f->text && !f->b[f->have])) f->have++;
  f->ended = f->have < 512; return (int64_t)f->have;
}
static int64_t opened(const char *s, uint64_t flags, int fd) {
  uint64_t n; struct File *f = &file[fd]; if (flags & 3) return ROFS;
  memset(f, 0, sizeof *f);
  if (s[0] == '/' && s[1] == 'r' && number(s + 2, &n) && n < RIGHTS->reads) { f->text = 1; f->at = RIGHTS->read[n].first; f->end = f->at + RIGHTS->read[n].count; }
  else if (!memcmp(s, "/block/", strlen(s) < 7 ? strlen(s) + 1 : 7) && number(s + 7, &n)) { f->at = n; f->end = n + 1; }
  else return NOENT;
  int64_t r = load(f); if (r < 0) return r;        /* no right: seen at once, as with Linux's open */
  f->open = 1; return fd;
}
static int64_t get(uint64_t fd, unsigned char *to, size_t n) {
  if (fd == 0 && !file[0].open) { if (!RIGHTS->reads) return 0; int64_t r = opened("/r0", 0, 0); if (r < 0) return r; }
  if (fd > 15 || !file[fd].open) return BADF;
  struct File *f = &file[fd]; if (!n) return 0;
  if (f->from == f->have) { int64_t r = load(f); if (r <= 0) return r; }
  if (n > f->have - f->from) n = f->have - f->from;
  memcpy(to, f->b + f->from, n); f->from += n; return (int64_t)n;
}
static int64_t put(uint64_t fd, const unsigned char *p, size_t n) {
  if (fd != 1 && fd != 2) return BADF;
  size_t k = n < 4096 ? n : 4096; if (!k) return 0; int64_t r = print_part(p, k); return r == YES ? (int64_t)k : r;
}
long lb_answer(long k, long a, long b, long c, long d, long e, long g) {
  (void)d; (void)e; (void)g;
  switch (k) {
    case N_read: return get((uint64_t)a, (void *)b, (size_t)c);
    case N_write: return put((uint64_t)a, (void *)b, (size_t)c);
    case N_readv: case N_writev: { const Part *v = (void *)b; long s = 0;
      for (long i = 0; i < c; i++) { long r = k == N_readv ? get((uint64_t)a, (void *)v[i].p, v[i].n) : put((uint64_t)a, v[i].p, v[i].n); if (r < 0) return s ? s : r; s += r; if ((size_t)r < v[i].n) break; }
      return s; }
    case N_open: for (int i = 3; i < 16; i++) if (!file[i].open) return opened((void *)a, (uint64_t)b, i); return NFILE;
    case N_close: if ((unsigned long)a > 15) return BADF; file[a].open = 0; return 0;
    case N_lseek: return SPIPE;
    case N_ioctl: return NOTTY;
    case N_fcntl: case N_munmap: case N_mprotect: case N_madvise: return 0;
    case N_brk: return 0;                          /* musl then asks mmap */
    case N_mmap: { size_t n = ((size_t)b + 4095) & ~4095ul; if (!b || a || !(d & 32)) return INVAL; if (n > (16u << 20) - used) return NOMEM; void *p = OUTPUT + used; used += n; return (long)p; }
    case N_set_thread_area: lb_tp = (uintptr_t)a; return 0;
    case N_set_tid_address: return 1;
    case N_exit: case N_exit_group: finish((int)a & 255);
  }
  say("[no answer to request "); say_number(k); say("]\n"); return E_NOSYS;
}
