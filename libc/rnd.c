/* SPDX-License-Identifier: GPL-2.0-only
   The random numbers a program gets (random.c): every length exactly, by each of the names. The last line is different each time. */
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/random.h>
#include <unistd.h>
static unsigned char big[(1 << 20) + 16];
int main(void) {
  static const long n[] = { 0, 1, 7, 8, 256, 1 << 20 };
  for (unsigned i = 0; i < sizeof n / sizeof *n; i++) {
    memset(big, 0xA5, sizeof big); errno = 0; long r = getrandom(big, n[i], 0);
    if (r != n[i]) { printf("getrandom %ld: %ld, error %d\n", n[i], r, errno); return 1; }
    for (int k = 0; k < 16; k++) assert(big[n[i] + k] == 0xA5);      /* not one byte more */
    if (n[i] == 1 << 20) { long seen[256] = { 0 }; for (long k = 0; k < n[i]; k++) seen[big[k]]++; for (int v = 0; v < 256; v++) assert(seen[v] > 3500 && seen[v] < 4700); }
    printf("getrandom %ld: all\n", n[i]);
  }
  unsigned char a[32] = { 0 }, b[32] = { 0 }, zero[32] = { 0 };
  int f = open("/dev/urandom", O_RDONLY); assert(f >= 0 && read(f, a, 32) == 32 && close(f) == 0 && memcmp(a, zero, 32));
  f = open("/dev/random", O_RDONLY); assert(f >= 0 && read(f, b, 32) == 32 && memcmp(a, b, 32));
  assert(!getentropy(a, 256 > 32 ? 32 : 256)); const unsigned char *at = (void *)getauxval(AT_RANDOM); assert(at && memcmp(at, zero, 16));
  printf("now:"); for (int i = 0; i < 8; i++) printf(" %02x%02x", a[i], at[i]); printf("\n"); return 0;
}
