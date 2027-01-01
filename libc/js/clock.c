/* SPDX-License-Identifier: GPL-2.0-only */
/* only for this trial: the box has no clock. A count that goes on by 1 microsecond for each question; no time of day. */
#include <time.h>
#include <sys/time.h>
static long n;
int __wrap_clock_gettime(clockid_t c, struct timespec *t) { (void)c; n++; t->tv_sec = 1800000000 + n / 1000000; t->tv_nsec = n % 1000000 * 1000; return 0; }
int __wrap_gettimeofday(struct timeval *t, void *z) { (void)z; n++; t->tv_sec = 1800000000 + n / 1000000; t->tv_usec = n % 1000000; return 0; }
