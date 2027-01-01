/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   MUST FIX BEFORE SHIPPING: ONE SOURCE ONLY, NOT FOR REAL KEYS. See Testing/notes/MUST_FIX_RANDOMNESS.md on keep_round1_extras.

   Every random number of a program in LeanBox comes from this one function: the processor's `rdrand`, as the owner decided for now. A mixed source (a request to the system, several sources, as Linux does) is to replace it.
   Never another source, a constant, the time, or a smaller answer that looks complete: n bytes, or -EIO and nothing.
   `cpuid` is NOT asked whether `rdrand` is there: ring.S makes `cpuid` a fault in ring 3 where the processor can (the T480's does). On a processor without `rdrand` the program is stopped at the instruction. */
#include "guest.h"
long lb_random(void *to, long n);
/* Intel SDM, "Random Number Generator": the carry flag says whether there is a number; try 10 times */
static int one(uint64_t *r) {
  for (int i = 0; i < 10; i++) { unsigned char ok; __asm__ volatile("rdrand %0; setc %1" : "=r"(*r), "=qm"(ok) : : "cc"); if (ok) return 1; }
  return 0;
}
static uint64_t last; static int tried, broken;
/* a number that is the one before, all 0 or all ones: a generator that is stuck (some AMD processors gave all ones and said all is well). With a working one this happens once in 2^62 */
static int next(uint64_t *r) { if (!one(r) || *r == last || !*r || !~*r) return 0; last = *r; return 1; }
long lb_random(void *to, long n) {
  unsigned char *t = to; uint64_t r;
  if (!tried) { tried = 1; for (int i = 0; i < 16; i++) if (!next(&r)) broken = 1; }      /* the first 16 values are looked at and thrown away */
  for (long done = 0; !broken && done < n; done += 8) {
    if (!next(&r)) { broken = 1; break; }
    memcpy(t + done, &r, n - done < 8 ? (size_t)(n - done) : 8);
  }
  if (!broken) return n;
  memset(to, 0, (size_t)n); static const char line[] = "the processor's random number generator is broken: no random numbers\n"; (void)print_part(line, sizeof line - 1); return -5;
}
