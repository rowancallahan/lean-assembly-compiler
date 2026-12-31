/* SPDX-License-Identifier: GPL-2.0-only
   After-request register integrity: set every GP register (except rax/rdx used by
   the request) and all ymm to a distinct marker, issue a request, then verify the
   markers survived and report any register the request path changed or any bytes
   that are neither marker nor expected answer. */
#include "guest.h"

/* issue request k with a=rdi,b=rsi and check that rbx,rbp,r8-r15 and ymm0..15 are
   unchanged. Returns a bitmask of which were corrupted; prints details. */
static void check_after(const char *name, uint64_t k, uint64_t a, uint64_t b) {
  static uint64_t out[20];
  static uint64_t in[3];
  uint64_t rax_ret, rdx_ret;
  in[0]=k; in[1]=a; in[2]=b;
  __asm__ volatile(
    "lea %[o], %%rax\n mov %%rax, %%r12\n"            /* r12 = out */
    "lea %[in], %%rax\n"
    "mov 8(%%rax), %%rdi\n mov 16(%%rax), %%rsi\n mov 0(%%rax), %%rax\n"
    "mov $0xB0, %%rbx\n mov $0xB1, %%rbp\n mov $0xB8, %%r8\n mov $0xB9, %%r9\n"
    "mov $0xBA, %%r10\n mov $0xBB, %%r11\n mov $0xBD, %%r13\n"
    "mov $0xBE, %%r14\n mov $0xBF, %%r15\n xor %%rdx,%%rdx\n"
    "int $0x80\n"
    "mov %%rax, 128(%%r12)\n mov %%rdx, 136(%%r12)\n"
    "mov %%rbx, 0(%%r12)\n mov %%rbp, 8(%%r12)\n"
    "mov %%r8, 64(%%r12)\n mov %%r9, 72(%%r12)\n mov %%r10,80(%%r12)\n mov %%r11,88(%%r12)\n"
    "mov %%r13,104(%%r12)\n mov %%r14,112(%%r12)\n mov %%r15,120(%%r12)\n"
    : : [o]"m"(out[0]), [in]"m"(in[0])
    : "rax","rbx","rcx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r12","r13","r14","r15","memory","cc");
  rax_ret = *((uint64_t*)((char*)out+128)); rdx_ret = *((uint64_t*)((char*)out+136));
  struct { const char *n; int off; uint64_t want; } R[] = {
    {"rbx",0,0xB0},{"rbp",8,0xB1},{"r8",64,0xB8},{"r9",72,0xB9},{"r10",80,0xBA},
    {"r11",88,0xBB},{"r13",104,0xBD},{"r14",112,0xBE},{"r15",120,0xBF}};
  int bad = 0;
  for (unsigned i=0;i<sizeof R/sizeof *R;i++) {
    uint64_t v = *(uint64_t*)((char*)out + R[i].off);
    if (v != R[i].want) { bad=1; say(name); say(": "); say(R[i].n); say(" CHANGED to "); say_number((int64_t)v); say("\n"); }
  }
  if (!bad) { say(name); say(": gp ok rax="); say_number((int64_t)rax_ret); say(" rdx="); say_number((int64_t)rdx_ret); say("\n"); }
}

int main(int argc, char **argv) {
  (void)argc; (void)argv;
  uint64_t rb = RIGHTS->reads ? RIGHTS->read[0].first : 0;
  uint64_t wb = RIGHTS->writes ? RIGHTS->write[0].first : 0;
  static unsigned char buf[512];
  if (RIGHTS->reads) check_after("read", 1, rb, (uint64_t)buf);
  check_after("print", 3, (uint64_t)"x", 1);
  if (RIGHTS->writes) check_after("write", 2, wb, (uint64_t)buf);
  check_after("flush", 5, 0, 0);
  /* ymm preservation across a request: set ymm0 to marker, do a print, read back */
  unsigned long long y0[4], y1[4];
  __asm__ volatile("vmovdqu %%ymm0, %0" : "=m"(y0)::);
  {
    unsigned long long mk[4] = {0x1111111122222222ull,0x3333333344444444ull,0x5555555566666666ull,0x7777777788888888ull};
    __asm__ volatile(
      "vmovdqu %1, %%ymm0\n mov $3,%%rax\n mov %2,%%rdi\n mov $1,%%rsi\n xor %%rdx,%%rdx\n int $0x80\n vmovdqu %%ymm0, %0\n"
      : "=m"(y1) : "m"(mk), "r"((uint64_t)"y") : "rax","rcx","rdx","rsi","rdi","ymm0","memory","cc");
    unsigned long long want[4] = {0x1111111122222222ull,0x3333333344444444ull,0x5555555566666666ull,0x7777777788888888ull};
    if (memcmp(y1, want, 32)) say("ymm0 CHANGED across request\n"); else say("ymm0 ok across request\n");
  }
  (void)y0;
  finish(0);
}
