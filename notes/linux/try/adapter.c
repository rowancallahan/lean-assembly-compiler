// SPDX-License-Identifier: GPL-2.0-only
/* EXPERIMENT, not a sandbox and nothing of it is proved. adapter [-x] [-f FILE]... PROGRAM ARGS...
   Loads a static ELF program of Linux into this process and answers its system calls from the table in `answer`; files are the ones given with -f, held in memory and read only.
   A seccomp filter turns every `syscall` of an instruction below 4 GiB (the program; this loader and its libc lie far above) into SIGSYS.
   Of Linux it uses only: write to 1 and 2, exit, the FS base, and memory that was mapped before the program starts.
   -x: as in LeanBox, `cpuid` and `rdtsc` are faults. Anything not foreseen stops with a message and status 125. */
#define _GNU_SOURCE
#include <assert.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <asm/prctl.h>

#define NFILE 16
#define NFD 32
#define BRK_AT 0x40000000ul
#define BRK_LEN 0x04000000ul
#define MAP_AT 0x200000000ul
#define MAP_LEN 0x1000000000ul
#define PIE_AT 0x10000000ul

static struct { const char *name; const unsigned char *data; long size; } files[NFILE];
static int nfiles;
static struct { int used, file; long pos; } fds[NFD];   /* file -1, -2, -3: standard input, output, messages of the process */
static unsigned long brk_now = BRK_AT, map_next = MAP_AT;

/* Linux directly: no libc here, since FS belongs to the program while `answer` runs */
static long sys(long n, long a, long b, long c) {
  long r; __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory"); return r;
}
static void put(const char *s) { sys(SYS_write, 2, (long)s, strlen(s)); }
static _Noreturn void stop(const char *what, long n) {
  char b[24]; int i = 23; unsigned long u = n < 0 ? -n : n; b[i] = 0;
  do b[--i] = '0' + u % 10; while (u /= 10);
  put("adapter: "); put(what); put(" "); if (n < 0) put("-"); put(b + i); put("\n");
  for (;;) sys(SYS_exit_group, 125, 0, 0);
}

static int find(const char *name) {
  if (name[0] == '.' && name[1] == '/') name += 2;
  for (int i = 0; i < nfiles; i++) if (!strcmp(files[i].name, name)) return i;
  return -1;
}
static long do_open(const char *name, long flags) {
  if ((flags & O_ACCMODE) != O_RDONLY || (flags & (O_CREAT | O_TRUNC))) return -EROFS;
  int f = find(name); if (f < 0) return -ENOENT;
  for (int d = 0; d < NFD; d++) if (!fds[d].used) { fds[d].used = 1; fds[d].file = f; fds[d].pos = 0; return d; }
  return -EMFILE;
}
static int good(long d) { return d >= 0 && d < NFD && fds[d].used; }
static long do_pread(long d, void *to, long n, long at) {
  if (!good(d)) return -EBADF;
  if (fds[d].file < 0) { if (fds[d].file == -1) return 0; return -EBADF; }   /* standard input is empty */
  long size = files[fds[d].file].size; if (at < 0 || n < 0) return -EINVAL;
  if (at > size) return 0; if (n > size - at) n = size - at;
  memcpy(to, files[fds[d].file].data + at, n); return n;
}
static long do_read(long d, void *to, long n) { long r = do_pread(d, to, n, good(d) ? fds[d].pos : 0); if (r > 0) fds[d].pos += r; return r; }
static long do_write(long d, const void *from, long n) {
  if (!good(d)) return -EBADF;
  if (fds[d].file >= -1) return -EBADF;
  long r = sys(SYS_write, -1 - fds[d].file, (long)from, n); if (r < 0) stop("the real write failed", r); return r;
}
static long do_stat(int f, int tty, struct stat *s) {
  memset(s, 0, sizeof *s);
  s->st_mode = tty ? S_IFCHR | 0620 : S_IFREG | 0444; s->st_nlink = 1; s->st_blksize = 4096; s->st_ino = tty ? 1 : f + 2; s->st_dev = 1;
  if (!tty) { s->st_size = files[f].size; s->st_blocks = (files[f].size + 511) / 512; }
  return 0;
}
static long do_mmap(unsigned long at, unsigned long len, long prot, long flags, long d, long off) {
  if (at || (flags & MAP_FIXED)) stop("mmap at a chosen address", at);
  if (!len || len > MAP_LEN) return -ENOMEM;
  unsigned long n = (len + 4095) & ~4095ul, r = map_next;
  if (n > MAP_AT + MAP_LEN - r) return -ENOMEM;
  if (prot & PROT_EXEC) stop("mmap of executable memory", prot);
  if (!(flags & MAP_ANONYMOUS)) {                    /* a file: a private copy */
    if ((flags & MAP_SHARED) && (prot & PROT_WRITE)) return -EACCES;
    long got = do_pread(d, (void *)r, len, off); if (got < 0) return got;
  }
  map_next += n; return r;                           /* never given out twice, so always zero */
}

static long answer(long n, const long *a) {
  switch (n) {
  case SYS_read: return do_read(a[0], (void *)a[1], a[2]);
  case SYS_pread64: return do_pread(a[0], (void *)a[1], a[2], a[3]);
  case SYS_write: return do_write(a[0], (void *)a[1], a[2]);
  case SYS_readv: case SYS_writev: {
    const struct iovec *v = (void *)a[1]; long all = 0;
    for (long i = 0; i < a[2]; i++) {
      long r = n == SYS_readv ? do_read(a[0], v[i].iov_base, v[i].iov_len) : do_write(a[0], v[i].iov_base, v[i].iov_len);
      if (r < 0) return all ? all : r;
      all += r; if (r < (long)v[i].iov_len) break;
    }
    return all; }
  case SYS_sendfile: {
    if (a[2]) stop("sendfile with an offset", a[2]);
    if (!good(a[1]) || fds[a[1]].file < 0) return -EINVAL;
    long f = fds[a[1]].file, left = files[f].size - fds[a[1]].pos; if (left < 0) left = 0; if (left > a[3]) left = a[3];
    long r = do_write(a[0], files[f].data + fds[a[1]].pos, left); if (r > 0) fds[a[1]].pos += r; return r; }
  case SYS_open: return do_open((char *)a[0], a[1]);
  case SYS_openat: if ((int)a[0] != AT_FDCWD && ((char *)a[1])[0] != '/') return -ENOTDIR; return do_open((char *)a[1], a[2]);
  case SYS_close: if (!good(a[0])) return -EBADF; fds[a[0]].used = 0; return 0;
  case SYS_dup:                                           /* the copy has its own position, unlike Linux: only for 0, 1, 2 */
    if (!good(a[0])) return -EBADF; if (fds[a[0]].file >= 0) stop("dup of a file", a[0]);
    for (int d = 0; d < NFD; d++) if (!fds[d].used) { fds[d] = fds[a[0]]; return d; }
    return -EMFILE;
  case SYS_lseek: {
    if (!good(a[0])) return -EBADF; if (fds[a[0]].file < 0) return -ESPIPE;
    long p = a[2] == SEEK_SET ? a[1] : a[2] == SEEK_CUR ? fds[a[0]].pos + a[1] : a[2] == SEEK_END ? files[fds[a[0]].file].size + a[1] : -1;
    if (p < 0) return -EINVAL; return fds[a[0]].pos = p; }
  case SYS_fstat: if (!good(a[0])) return -EBADF; return do_stat(fds[a[0]].file, fds[a[0]].file < 0, (void *)a[1]);
  case SYS_newfstatat: {
    const char *p = (char *)a[1];
    if (!p[0] && (a[3] & AT_EMPTY_PATH)) { if (!good(a[0])) return -EBADF; return do_stat(fds[a[0]].file, fds[a[0]].file < 0, (void *)a[2]); }
    int f = find(p); if (f < 0) return -ENOENT; return do_stat(f, 0, (void *)a[2]); }
  case SYS_fcntl: if (!good(a[0])) return -EBADF; if (a[1] == F_GETFL) return O_RDONLY; if (a[1] == F_SETFD || a[1] == F_GETFD) return 0; return -EINVAL;
  case SYS_ioctl: return -ENOTTY;
  case SYS_brk: {
    unsigned long to = a[0];
    if (to >= BRK_AT && to <= BRK_AT + BRK_LEN) { if (to < brk_now) memset((void *)to, 0, brk_now - to); brk_now = to; }
    return brk_now; }
  case SYS_mmap: return do_mmap(a[0], a[1], a[2], a[3], a[4], a[5]);
  case SYS_munmap: case SYS_madvise: return 0;        /* memory is not given back */
  case SYS_mprotect: if (a[2] & PROT_EXEC) stop("mprotect to executable", a[2]); return 0;   /* a pretence: nothing becomes read only */
  case SYS_arch_prctl: if (a[0] != ARCH_SET_FS) return -EINVAL; return sys(SYS_arch_prctl, ARCH_SET_FS, a[1], 0);
  case SYS_set_tid_address: case SYS_getpid: return 1;
  case SYS_set_robust_list: return 0;                  /* there is one thread */
  case SYS_rseq: return -ENOSYS;
  case SYS_prlimit64:
    if (a[0] || a[2] || a[1] != 3 /* RLIMIT_STACK */) return -EPERM;
    if (a[3]) { uint64_t *l = (void *)a[3]; l[0] = l[1] = 8 << 20; } return 0;
  case SYS_readlinkat: return -ENOENT;
  case SYS_getrandom: {                                 /* NOT random; LeanBox would use rdrand */
    for (long i = 0; i < a[1]; i++) ((unsigned char *)a[0])[i] = 0x5a + 37 * i; return a[1]; }
  case SYS_getuid: case SYS_getgid: case SYS_geteuid: case SYS_getegid: return 0;
  case SYS_prctl: return -EINVAL;
  case SYS_uname: {
    char *u = (void *)a[0]; memset(u, 0, 6 * 65); strcpy(u, "Linux"); strcpy(u + 65, "box"); strcpy(u + 130, "6.0.0"); strcpy(u + 260, "x86_64"); return 0; }
  case SYS_exit: case SYS_exit_group: for (;;) sys(SYS_exit_group, a[0], 0, 0);
  }
  stop("unknown call", n);
}

static void on_sigsys(int sig, siginfo_t *si, void *ctx) {
  (void)sig; greg_t *r = ((ucontext_t *)ctx)->uc_mcontext.gregs;
  long a[6] = { r[REG_RDI], r[REG_RSI], r[REG_RDX], r[REG_R10], r[REG_R8], r[REG_R9] };
  if (si->si_arch != AUDIT_ARCH_X86_64) stop("a call of another kind (int 0x80)", si->si_syscall);
  r[REG_RAX] = answer(si->si_syscall, a);
}

static unsigned char *read_file(const char *name, long *size) {
  int fd = open(name, O_RDONLY); assert(fd >= 0);
  struct stat s; assert(!fstat(fd, &s) && S_ISREG(s.st_mode));
  unsigned char *p = malloc(s.st_size + 1); assert(p);
  for (long done = 0; done < s.st_size;) { long r = read(fd, p + done, s.st_size - done); assert(r > 0); done += r; }
  assert(!close(fd)); *size = s.st_size; return p;
}
static void *fixed(unsigned long at, unsigned long len) {
  void *p = mmap((void *)at, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0);
  assert(p == (void *)at); return p;
}

int main(int argc, char **argv) {
  int i = 1, trap = 0;
  for (; i < argc && argv[i][0] == '-'; i++) {
    if (!strcmp(argv[i], "-x")) trap = 1;
    else { assert(!strcmp(argv[i], "-f") && i + 1 < argc && nfiles < NFILE); files[nfiles].name = argv[++i]; files[nfiles].data = read_file(argv[i], &files[nfiles].size); nfiles++; }
  }
  assert(i < argc);
  long size; unsigned char *elf = read_file(argv[i], &size);
  Elf64_Ehdr *h = (void *)elf; assert(size > (long)sizeof *h && !memcmp(h->e_ident, ELFMAG, 4) && h->e_machine == EM_X86_64 && (h->e_type == ET_EXEC || h->e_type == ET_DYN));
  unsigned long bias = h->e_type == ET_DYN ? PIE_AT : 0, phdr = 0;
  Elf64_Phdr *ph = (void *)(elf + h->e_phoff); assert(h->e_phoff + h->e_phnum * sizeof *ph <= (unsigned long)size);
  for (int k = 0; k < h->e_phnum; k++) {
    assert(ph[k].p_type != PT_INTERP);
    if (ph[k].p_type != PT_LOAD) continue;
    unsigned long at = bias + ph[k].p_vaddr, lo = at & ~4095ul, hi = (at + ph[k].p_memsz + 4095) & ~4095ul;
    assert(hi <= BRK_AT && ph[k].p_offset + ph[k].p_filesz <= (unsigned long)size);
    fixed(lo, hi - lo); memcpy((void *)at, elf + ph[k].p_offset, ph[k].p_filesz);
    assert(!mprotect((void *)lo, hi - lo, (ph[k].p_flags & PF_R ? PROT_READ : 0) | (ph[k].p_flags & PF_W ? PROT_WRITE : 0) | (ph[k].p_flags & PF_X ? PROT_EXEC : 0)));
    if (h->e_phoff >= ph[k].p_offset && h->e_phoff < ph[k].p_offset + ph[k].p_filesz) phdr = at + h->e_phoff - ph[k].p_offset;
  }
  fixed(BRK_AT, BRK_LEN); fixed(MAP_AT, MAP_LEN);
  /* the first stack: argc, argv, 0, envp (none), 0, auxv */
  unsigned long len = 8 << 20; unsigned char *st = mmap(0, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); assert(st != MAP_FAILED);
  char *top = (char *)st + len - 16; for (int k = 0; k < 16; k++) top[k] = k * 11 + 3;      /* AT_RANDOM: fixed */
  unsigned long aux[] = { AT_PHDR, phdr, AT_PHENT, sizeof *ph, AT_PHNUM, h->e_phnum, AT_PAGESZ, 4096, AT_ENTRY, bias + h->e_entry,
    AT_RANDOM, (unsigned long)top, AT_HWCAP, getauxval(AT_HWCAP), AT_UID, 0, AT_EUID, 0, AT_GID, 0, AT_EGID, 0, AT_SECURE, 0, AT_NULL, 0 };
  /* phdr stays 0 if no segment holds the program headers (doppio); Linux gives 0 then, too */
  int n = argc - i; char *words[64]; assert(n < 64); char *p = top;
  for (int k = n - 1; k >= 0; k--) { p -= strlen(argv[i + k]) + 1; strcpy(p, argv[i + k]); words[k] = p; }
  unsigned long cells = 1 + n + 1 + 1 + sizeof aux / 8, *sp = (void *)(((unsigned long)p - cells * 8) & ~15ul), *s = sp;
  *s++ = n; for (int k = 0; k < n; k++) *s++ = (unsigned long)words[k]; *s++ = 0; *s++ = 0; memcpy(s, aux, sizeof aux);
  for (int d = 0; d < 3; d++) { fds[d].used = 1; fds[d].file = -1 - d; }
  /* the traps */
  stack_t alt = { .ss_sp = malloc(1 << 16), .ss_size = 1 << 16 }; assert(alt.ss_sp && !sigaltstack(&alt, 0));
  struct sigaction sa = { .sa_sigaction = on_sigsys, .sa_flags = SA_SIGINFO | SA_ONSTACK }; assert(!sigaction(SIGSYS, &sa, 0));
  struct sock_filter f[] = {
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, instruction_pointer) + 4),
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 1),
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_TRAP),
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW) };
  struct sock_fprog prog = { sizeof f / sizeof *f, f };
  assert(!prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) && !prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog));
  if (trap) assert(!syscall(SYS_arch_prctl, ARCH_SET_CPUID, 0) && !prctl(PR_SET_TSC, PR_TSC_SIGSEGV));
  __asm__ volatile("mov %0, %%rsp; xor %%edx, %%edx; jmp *%1" :: "r"(sp), "r"(bias + h->e_entry) : "memory");
  __builtin_unreachable();
}
