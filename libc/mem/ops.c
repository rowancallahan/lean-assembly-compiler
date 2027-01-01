/* SPDX-License-Identifier: GPL-2.0-only
   ops SEED COUNT: random file operations, each with its answer and errno; then the whole tree. In the box the files are in memory (memfiles.c); on Linux in an empty folder. The two must print the same. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
static unsigned long state; static int any(int n) { state = state * 6364136223846793005UL + 1442695040888963407UL; return (state >> 33) % n; }
static const char *names[] = { "a", "b", "c", "d", "d/a", "d/b", "d/e", "d/e/a", "f", "f/a", "a name longer than the old ones.text" };
static const char *name(void) { return names[any(sizeof names / sizeof *names)]; }
static int by_name(const void *a, const void *b) { return strcmp(a, b); }
static void tree(const char *at) {
  DIR *d = opendir(*at ? at : "."); if (!d) { printf("opendir %s: %d\n", at, errno); return; }
  static char stack[8][64][80]; static int depth; char (*n)[80] = stack[depth]; int k = 0;
  for (struct dirent *e; (e = readdir(d));) if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..") && !(!*at && !strcmp(e->d_name, "tmp")))      /* the box has a /tmp from the start */ snprintf(n[k++], 80, "%s", e->d_name);
  closedir(d); qsort(n, k, 80, by_name);
  for (int i = 0; i < k; i++) {
    char p[200]; snprintf(p, sizeof p, "%s%s%s", at, *at ? "/" : "", n[i]); struct stat s; if (stat(p, &s)) { printf("stat %s: %d\n", p, errno); continue; }
    if (S_ISDIR(s.st_mode)) { printf("%s/\n", p); depth++; tree(p); depth--; }
    else { FILE *f = fopen(p, "r"); unsigned long sum = 0, len = 0; for (int c; f && (c = getc(f)) != EOF; len++) sum = sum * 31 + c; if (f) fclose(f); printf("%s %ld %lu %lu\n", p, (long)s.st_size, len, sum); }
  }
}
int main(int argc, char **argv) {
  static char buf[20000], got[20000]; state = atoi(argv[1]); int count = atoi(argv[2]); int fd[6] = { -1, -1, -1, -1, -1, -1 };
#define say(what, r) do { long r_ = (r); printf("%d %s %ld %d\n", i, what, r_, r_ < 0 ? errno : 0); } while (0)
  for (int i = 0; i < count; i++) {
    int k = any(6), op = any(16); struct stat s;
    if (op < 3) {
      if (fd[k] >= 0) close(fd[k]);
      static const int how[] = { O_RDONLY, O_WRONLY | O_CREAT | O_TRUNC, O_RDWR | O_CREAT, O_WRONLY | O_CREAT | O_APPEND, O_RDWR, O_WRONLY | O_CREAT | O_EXCL, O_RDWR | O_CREAT | O_TRUNC };
      int h = any(7); const char *n = name(); fd[k] = open(n, how[h], 0644); say(n, fd[k] < 0 ? -1 : 0);
    } else if (op < 6) { long n = any(4) ? any(100) : any(20000); for (long j = 0; j < n; j++) buf[j] = 'a' + (i + j) % 26; say("write", fd[k] < 0 ? -2 : write(fd[k], buf, n)); }
    else if (op < 8) { long r = fd[k] < 0 ? -2 : read(fd[k], got, any(3) ? any(200) : sizeof got); say("read", r); unsigned long sum = 0; for (long j = 0; j < r; j++) sum = sum * 31 + (unsigned char)got[j]; printf("  %lu\n", sum); }
    else if (op == 8) { int w = any(3); say("seek", fd[k] < 0 || (!fstat(fd[k], &s) && S_ISDIR(s.st_mode)) ? -2 : lseek(fd[k], any(3) ? any(300) - 50 : any(30000), w)); }
    else if (op == 9) { say("ftruncate", fd[k] < 0 ? -2 : ftruncate(fd[k], any(2) ? any(100) : any(10000))); }
    else if (op == 10) { const char *a = name(), *b = name(); printf("%s > %s\n", a, b); say("rename", rename(a, b)); }
    else if (op == 11) { const char *n = name(); say(n, any(3) ? unlink(n) : rmdir(n)); }
    else if (op == 12) { const char *n = name(); say(n, mkdir(n, 0755)); }
    else if (op == 13) { const char *n = name(); int r = stat(n, &s); say(n, r); if (!r) printf("  %d %ld\n", S_ISDIR(s.st_mode), S_ISDIR(s.st_mode) ? 0 : (long)s.st_size); }
    else if (op == 14) { int j = any(6); if (fd[k] >= 0 && fd[j] < 0) { fd[j] = dup(fd[k]); say("dup", fd[j] < 0 ? -1 : 0); } }
    else { if (fd[k] >= 0) say("close", close(fd[k])); fd[k] = -1; }
  }
  tree(""); return 0;
}
