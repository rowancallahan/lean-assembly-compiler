/* SPDX-License-Identifier: GPL-2.0-only
   EVIL2 WORD [N]: one probe that must NOT escape ring 3 and must stop the program
   (or legally complete). Driver records the outcome message and checks the disk is
   unchanged. Covers the attack-2 items not already in guest/hostile.c. */
#include "guest.h"
static unsigned char page[8192] __attribute__((aligned(4096)));
static uint64_t number(const char *s){uint64_t n=0;for(;*s;s++){must(*s>='0'&&*s<='9');n=n*10+(uint64_t)(*s-'0');}return n;}

int main(int argc, char **argv){
  must(argc>=2); const char *w=argv[1]; uint64_t n=argc>2?number(argv[2]):0;
  uint64_t rb=RIGHTS->reads?RIGHTS->read[0].first:0;
  uint64_t wb=RIGHTS->writes?RIGHTS->write[0].first:0;
  struct __attribute__((packed)){uint16_t size;uint64_t at;} t={0xFFFF,(uint64_t)page};
  uint16_t sel; (void)sel; (void)rb;
#define IS(name) if(!strcmp(w,name))
#define DO(name,...) IS(name) __asm__ volatile(__VA_ARGS__)
  /* --- read-only descriptor-table / status instructions (UMIP should trap, else they reveal) --- */
  IS("sgdt"){__asm__ volatile("sgdt %0":"=m"(t)); say("sgdt at "); say_number((int64_t)t.at); say("\n");}
  IS("sldt"){__asm__ volatile("sldt %0":"=m"(sel)); say("sldt "); say_number(sel); say("\n");}
  IS("str"){__asm__ volatile("str %0":"=m"(sel)); say("str "); say_number(sel); say("\n");}
  IS("smsw"){uint64_t v;__asm__ volatile("smsw %0":"=r"(v)); say("smsw "); say_number((int64_t)v); say("\n");}
  /* --- timing / perf / cpuid family --- */
  DO("rdtsc","rdtsc":::"rax","rdx");
  DO("rdtscp","rdtscp":::"rax","rdx","rcx");
  DO("rdpmc","xor %%ecx,%%ecx\n rdpmc":::"rax","rdx","rcx");
  DO("rdpru","xor %%ecx,%%ecx\n .byte 0x0f,0x01,0xfd":::"rax","rdx");
  IS("cpuid"){uint32_t a,b,c,d;__asm__ volatile("cpuid":"=a"(a),"=b"(b),"=c"(c),"=d"(d):"a"(0)); say("cpuid ok\n");}
  IS("xgetbv"){uint32_t a,d;__asm__ volatile("xgetbv":"=a"(a),"=d"(d):"c"(0)); say("xgetbv "); say_number(a); say("\n");}
  DO("wrfsbase","mov $0,%%rax\n .byte 0xf3,0x48,0x0f,0xae,0xd0":::"rax");   /* wrfsbase rax */
  DO("rdfsbase",".byte 0xf3,0x48,0x0f,0xae,0xc0":::"rax");                  /* rdfsbase rax */
  /* --- control flow to ring 0 / odd gates --- */
  DO("int3","int3");
  DO("icebp",".byte 0xf1");
  DO("into","mov $0x7fffffff,%%eax\n add %%eax,%%eax\n .byte 0xce":::"rax");  /* into: #OF in 64-bit is #UD */
  DO("ud2","ud2");
  DO("ud0",".byte 0x0f,0xff");
  DO("ud1",".byte 0x0f,0xb9");
  DO("vmcall",".byte 0x0f,0x01,0xc1");
  DO("vmmcall",".byte 0x0f,0x01,0xd9");
  DO("getsec",".byte 0x0f,0x37":::"rax");
  /* --- flags games --- */
  DO("popf_iopl","pushfq\n pop %%rax\n or $0x3000,%%rax\n push %%rax\n popfq":::"rax");   /* set IOPL=3 */
  DO("popf_nt","pushfq\n pop %%rax\n or $0x4000,%%rax\n push %%rax\n popfq":::"rax");      /* set NT */
  DO("cli_after_popf","pushfq\n pop %%rax\n and $~0x200,%%rax\n push %%rax\n popfq":::"rax"); /* clear IF via popf */
  /* --- segment register loads --- */
  IS("loadseg"){ sel=(uint16_t)n; __asm__ volatile("mov %0,%%ds"::"r"((uint32_t)sel)); say("ds loaded "); say_number(sel); say("\n"); }
  IS("loades"){ sel=(uint16_t)n; __asm__ volatile("mov %0,%%es"::"r"((uint32_t)sel)); say("es loaded\n"); }
  IS("loadfs"){ sel=(uint16_t)n; __asm__ volatile("mov %0,%%fs"::"r"((uint32_t)sel)); say("fs loaded\n"); }
  IS("loadgs"){ sel=(uint16_t)n; __asm__ volatile("mov %0,%%gs"::"r"((uint32_t)sel)); say("gs loaded\n"); }
  IS("loadss"){ sel=(uint16_t)n; __asm__ volatile("mov %0,%%ss"::"r"((uint32_t)sel)); say("ss loaded\n"); }
  /* --- fsbase via valid selector then read fs: does fs grant a nonzero base? --- */
  /* --- lock misuse: lock on a non-RMW / lock mov --- */
  DO("lockmov",".byte 0xf0\n mov %%eax,%%eax":::"rax");
  DO("locknop",".byte 0xf0,0x90");
  /* --- AVX-512 when XCR0 lacks it: zmm use should #UD --- */
  DO("zmm",".byte 0x62,0xf1,0x7c,0x48,0x28,0xc0");   /* vmovaps zmm0,zmm0 (EVEX) */
  DO("kmov",".byte 0xc5,0xf8,0x90,0xc0");            /* kmovw k0,k0 */
  /* --- 15+ byte instruction (too-long: many prefixes) --- */
  IS("toolong"){ __asm__ volatile(".byte 0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x90"); say("toolong ran\n"); }
  IS("way_toolong"){ __asm__ volatile(".byte 0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x2e,0x90"); say("ran\n"); }
  /* --- request with DF set, TF set, AC set, pending SSE exception --- */
  IS("df_read"){ __asm__ volatile("std"); uint64_t s; request(1, rb, (uint64_t)page, &s); __asm__ volatile("cld"); say("df read status "); say_number((int64_t)s); say("\n"); }
  IS("tf_read"){ __asm__ volatile("pushfq\n pop %%rax\n or $0x100,%%rax\n push %%rax\n popfq"::: "rax"); request(1, rb, (uint64_t)page, 0); say("tf survived\n"); }
  IS("ac_read"){ __asm__ volatile("pushfq\n pop %%rax\n or $0x40000,%%rax\n push %%rax\n popfq":::"rax"); request(1, rb, (uint64_t)page, 0); say("ac survived\n"); }
  IS("sse_pending"){ /* unmask invalid-op, then 0/0, then request */
    uint32_t mx=0x1f80 & ~0x80; __asm__ volatile("ldmxcsr %0"::"m"(mx));
    __asm__ volatile("xorps %%xmm0,%%xmm0\n divps %%xmm0,%%xmm0":::"xmm0");
    say("after bad divps\n"); }
  /* --- high halves of request register args (b has junk in high bits) --- */
  IS("highhalf"){ uint64_t s; uint64_t bl=(uint64_t)page | (0xDEADBEEFull<<32);
    /* length with high bits set but we call print with length=1 masked check: use a=ptr with high bits */
    uint64_t a=(uint64_t)page; (void)a; uint64_t r=request(3,(uint64_t)page,(1ull)|(0xAAAAAAAAull<<32),&s); say("print hugelen r="); say_number((int64_t)r); say("\n"); (void)bl; }
  /* --- overlapping src/target: read a block into the rights page / code page / input --- */
  IS("read_over_out"){ uint64_t r=request(1, rb, 0x82000000, 0); say("read->OUT r="); say_number((int64_t)r); say("\n"); }
  /* --- straddle end of code area: jump near top of 1MiB code window (no code) --- */
  IS("jump_codeend"){ void (*f)(void)=(void(*)(void))(0x80000000+0x100000-1); f(); }
  /* --- non-canonical stack then fault --- */
  IS("badrsp"){ __asm__ volatile("mov $0x1234567800000000,%%rsp\n ud2":::"rax"); }
  IS("rsp_forbidden"){ __asm__ volatile("mov $0xA0000000,%rsp\n ud2"); }   /* window hole */
  say("STILL HERE after "); say(w); say("\n"); return 3;
}
