/* SPDX-License-Identifier: GPL-2.0-only
   edge FILE: what a program can see of the table's answers. It prints them; the test compares with Linux. FILE: at least 10000 bytes. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>
static _Thread_local int mine = 7;
#define show(x) do { errno = 0; long v_ = (long)(x); printf("%-34s %ld %d\n", #x, v_, v_ < 0 ? errno : 0); } while (0)
int main(int argc, char **argv) {
  static char a[10000], b[10000], line[9001]; struct stat s;
  if (argc != 2) return 2;
  show(mine); mine++; show(mine);
  show(fstat(0, &s)); show(S_ISREG(s.st_mode));      /* standard input has no length that can be known */
  int f = open(argv[1], O_RDONLY); show(f);
  show(read(f, a, 0)); show(read(f, a, 5000));                    /* more than one block in one read */
  show(lseek(f, 0, SEEK_CUR)); show(read(f, a + 5000, 5000)); show(lseek(f, 10, SEEK_SET)); show(read(f, b, 7)); show(memcmp(a + 10, b, 7));
  show(pread(f, b, 100, 600)); show(memcmp(a + 600, b, 100)); show(lseek(f, 0, SEEK_CUR));
  show(fstat(f, &s)); show(S_ISREG(s.st_mode)); off_t size = s.st_size; show(size);
  show(lseek(f, -3, SEEK_END) == size - 3); show(read(f, b, 100)); show(read(f, b, 100)); show(lseek(f, 20000000, SEEK_SET)); show(read(f, b, 100)); show(lseek(f, -1, SEEK_SET));
  int g = dup(f); show(g); show(lseek(f, 5, SEEK_SET)); show(lseek(g, 0, SEEK_CUR)); show(close(f)); show(read(g, b, 3)); show(close(g)); show(read(g, b, 3)); show(close(g));
  f = open(argv[1], O_RDONLY); show(f); show(read(f, b, 10000)); show(memcmp(a, b, 10000)); show(close(f));
  show(open("nothing", O_RDONLY)); show(stat("nothing", &s)); show(access(argv[1], R_OK)); show(write(0 + 99, "x", 1));
  show(close(0)); show(read(0, b, 1)); show(open(argv[1], O_RDONLY));
  memset(line, '=', 8999); line[8999] = '\n'; fflush(stdout); long w = write(1, line, 9000); show(w);
  struct iovec v[3] = {{"one ", 4}, {"", 0}, {"two\n", 4}}; fflush(stdout); w = writev(1, v, 3); show(w);
  for (int i = 0; i < 100; i++) { char *p = malloc(1 << 20); if (!p) { printf("no memory at %d\n", i); return 1; } if (p[0] || p[(1 << 20) - 1]) { puts("old bytes"); return 1; } memset(p, 1, 1 << 20); free(p); }
  char *m = mmap(0, 100000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); show(m == MAP_FAILED); show(m[99999]); show(munmap(m, 100000));
  char *big = malloc(40 << 20); show(big != 0); if (!big || big[0] || big[(40 << 20) - 1]) { puts("no 40 MiB, or old bytes"); return 1; } memset(big, 1, 40 << 20); free(big);      /* one piece, all of it there */
  int z = open("/dev/null", O_RDWR); show(z >= 0); show(write(z, "gone", 4)); show(read(z, b, 4)); show(fstat(z, &s)); show(S_ISCHR(s.st_mode)); show(close(z));
  umask(027); show(umask(022)); show(waitpid(-1, 0, 0));
  int e[2]; show(pipe(e)); show(write(e[1], "through", 7)); show(fstat(e[0], &s)); show(S_ISFIFO(s.st_mode)); show(read(e[0], b, 3)); show(read(e[0], b + 3, 100)); show(memcmp(b, "through", 7));
  show(write(e[0], "x", 1)); show(close(e[1])); show(read(e[0], b, 1)); show(close(e[0])); show(pipe(e)); show(close(e[0])); signal(SIGPIPE, SIG_IGN); show(write(e[1], "x", 1)); show(close(e[1]));
  show(fcntl(1, F_SETFL, O_APPEND));
  show(open((const char *)0, O_RDONLY));      /* busybox vi with no file name does this: EFAULT, not a fault */
  show(pipe(e)); struct pollfd pf[2] = { { e[0], POLLIN, 0 }, { e[1], POLLOUT, 0 } }; show(poll(pf, 2, 0)); show(pf[0].revents); show(pf[1].revents); show(write(e[1], "x", 1)); show(poll(pf, 2, -1)); show(pf[0].revents);
  show(close(e[1])); show(read(e[0], b, 9)); show(poll(pf, 1, -1)); show(pf[0].revents); struct pollfd n = { 77, POLLIN, 0 }; show(poll(&n, 1, 0)); show(n.revents); show(close(e[0]));
  fputs("to stderr\n", stderr); return 3;
}
