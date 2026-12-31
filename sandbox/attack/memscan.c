/* SPDX-License-Identifier: GPL-2.0-only
   MEMSCAN: at entry, scan the process-visible RAM for any byte that is not zero,
   excluding our own code/data/stack. Reports the first non-zero location + value and
   a total count. All memory but code and input is promised zero at start. */
#include "guest.h"
static void scan(const char *name, uint64_t base, uint64_t len){
  volatile unsigned char *p = (unsigned char*)base;
  uint64_t cnt=0, first=~0ull; unsigned fb=0;
  for (uint64_t i=0;i<len;i++){ unsigned char v=p[i]; if(v){ if(first==~0ull){first=base+i;fb=v;} cnt++; } }
  say(name); say(": nonzero="); say_number((int64_t)cnt);
  if (cnt){ say(" first@"); say_number((int64_t)first); say(" val="); say_number(fb); }
  say("\n");
}
int main(int argc, char **argv){ (void)argc;(void)argv;
  scan("OUTPUT",   0x82000000, 16u<<20);
  scan("heap",     0x88100000, 40u<<20);   /* same region fillmem wrote */
  finish(0);
}
