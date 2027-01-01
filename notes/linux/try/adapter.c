// SPDX-License-Identifier: GPL-2.0-only
/* EXPERIMENT, not a sandbox and nothing of it is proved.
   adapter [-x] [-f FILE].. [-d IMAGE FIRST COUNT] PROGRAM ARGS..
   Loads a static ELF program of Linux into this process and answers its system calls from table.c. -f: a file held in memory. -d: a disk image, of which COUNT blocks from FIRST on may be read, a FAT32 volume.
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
#include "table.h"

#define NFILE 16
#define BRK_AT 0x40000000ul
#define BRK_LEN 0x04000000ul
#define MAP_AT 0x200000000ul
#define MAP_LEN 0x1000000000ul
#define PIE_AT 0x10000000ul

static struct table_file files[NFILE];
static unsigned char *disk; static long disk_blocks; static unsigned long long may_first, may_count;

/* Linux directly: no libc here, since FS belongs to the program while `answer` runs */
static long sys(long n, long a, long b, long c) {
  long r; __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory"); return r;
}
long host_write(int fd, const void *p, long n) { return sys(SYS_write, fd, (long)p, n); }
_Noreturn void host_exit(int status) { for (;;) sys(SYS_exit_group, status, 0, 0); }
long host_set_fs(unsigned long base) { return sys(SYS_arch_prctl, ARCH_SET_FS, base, 0); }
long host_random(void *to, long n) { for (long i = 0; i < n; i++) ((unsigned char *)to)[i] = 0x5a + 37 * i; return n; }   /* NOT random */
long host_read_block(unsigned long long b, void *to) {
  if (b < may_first || b - may_first >= may_count) return -EACCES;
  if (b >= (unsigned long long)disk_blocks) return -EIO;
  memcpy(to, disk + 512 * b, 512); return 0;
}

static void on_sigsys(int sig, siginfo_t *si, void *ctx) {
  (void)sig; greg_t *r = ((ucontext_t *)ctx)->uc_mcontext.gregs;
  long a[6] = { r[REG_RDI], r[REG_RSI], r[REG_RDX], r[REG_R10], r[REG_R8], r[REG_R9] };
  assert(si->si_arch == AUDIT_ARCH_X86_64);                        /* not `int 0x80` */
  r[REG_RAX] = answer(si->si_syscall, a[0], a[1], a[2], a[3], a[4], a[5]);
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
  int i = 1, trap = 0, nfiles = 0;
  for (; i < argc && argv[i][0] == '-'; i++) {
    if (!strcmp(argv[i], "-x")) trap = 1;
    else if (!strcmp(argv[i], "-f")) { assert(i + 1 < argc && nfiles < NFILE); files[nfiles].name = argv[++i]; files[nfiles].data = read_file(argv[i], &files[nfiles].size); nfiles++; }
    else { assert(!strcmp(argv[i], "-d") && i + 3 < argc); long n; disk = read_file(argv[i + 1], &n); disk_blocks = n / 512; may_first = strtoull(argv[i + 2], 0, 10); may_count = strtoull(argv[i + 3], 0, 10); i += 3; }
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
  struct table_setup setup = { files, nfiles, may_first, may_count, 0, 0, (void *)BRK_AT, BRK_LEN, (void *)MAP_AT, MAP_LEN };
  table_init(&setup);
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
