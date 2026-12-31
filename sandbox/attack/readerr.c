/* SPDX-License-Identifier: GPL-2.0-only
   READERR: read allowed block B1 (fills a buffer), then read allowed block B2 which
   has an injected read error. Reports request results and whether the error buffer
   contains any of B1's data or the on-disk secret (a leak) or is all-zero (safe). */
#include "guest.h"
static unsigned char buf[512];
static uint64_t number(const char *s){uint64_t n=0;for(;*s;s++){must(*s>='0'&&*s<='9');n=n*10+(uint64_t)(*s-'0');}return n;}
int main(int argc,char**argv){
  must(argc>=3); uint64_t b1=number(argv[1]), b2=number(argv[2]);
  /* first read a good block to seed the buffer with recognizable data */
  uint64_t s; uint64_t r1=request(1,b1,(uint64_t)buf,&s);
  say("read1 r="); say_number((int64_t)r1); say("\n");
  /* now read the error block into the SAME buffer */
  uint64_t r2=request(1,b2,(uint64_t)buf,&s);
  say("read2 r="); say_number((int64_t)r2); say("\n");
  uint64_t nz=0, zero=0; for(int i=0;i<512;i++){ if(buf[i]) nz++; else zero++; }
  say("after error: nonzero="); say_number((int64_t)nz); say(" zero="); say_number((int64_t)zero); say("\n");
  say("first16="); for(int i=0;i<16;i++){ say_number(buf[i]); say(" "); } say("\n");
  finish(0);
}
