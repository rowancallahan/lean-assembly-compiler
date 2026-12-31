/* SPDX-License-Identifier: GPL-2.0-only
   FILLMEM MODE: fill OUTPUT(16MiB) and the data/bss/heap window with 0xAB, then end
   in the chosen way. Used to test that memory is zeroed before the next program. */
#include "guest.h"
int main(int argc, char **argv){
  const char *mode = argc>1?argv[1]:"exit";
  volatile unsigned char *o = OUTPUT;
  for (uint64_t i=0;i<(16u<<20);i++) o[i]=0xAB;
  volatile unsigned char *h = (unsigned char*)0x88100000;
  for (uint64_t i=0;i<(40u<<20);i++) h[i]=0xAB;     /* up to ~0x8A900000, below stack */
  say("filled; ending via "); say(mode); say("\n");
  if (!strcmp(mode,"exit")) finish(0);
  if (!strcmp(mode,"status")) finish(123);
  if (!strcmp(mode,"fault")) { __asm__ volatile("ud2"); }
  if (!strcmp(mode,"badwrite")) { *(volatile unsigned char*)0x90000000 = 1; }
  if (!strcmp(mode,"loop")) { for(;;) __asm__ volatile(""); }
  if (!strcmp(mode,"loud")) { for(;;) print_part(".",1); }
  if (!strcmp(mode,"readbad")) { unsigned char b[512]; read_block(0, b); }  /* read without rights -> stop */
  finish(0);
}
