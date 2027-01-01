/* SPDX-License-Identifier: GPL-2.0-only
   HOSTILE asks: requests that must all be refused. HOSTILE WHAT [NUMBER]: one thing that must stop the program; if it does not, it says so. test.py knows what must come out. */
#include "guest.h"
static unsigned char page[8192] __attribute__((aligned(4096)));
static int bad;
static void refused(const char *what, int64_t why, int64_t answer) { if (answer != why) { bad = 1; say("NOT REFUSED, OR NOT FOR THIS REASON: "); say(what); say(": "); say_number(answer); say("\n"); } }
#define TWO(why, name, k, a, b) refused(name, why, request(k, (uint64_t)(a), (uint64_t)(b), 0))
static void asks(void) {
  must(RIGHTS->reads == 1 && RIGHTS->writes == 1); Space r = RIGHTS->read[0], w = RIGHTS->write[0]; must(r.first + r.count == w.first);
  uint64_t far[] = {0, 1, 2048, r.first - 1, w.first + w.count, 1ull << 32, (1ull << 32) + r.first, (1ull << 55) + r.first, 1ull << 63, ~0ull, ~0ull - 511};
  for (size_t i = 0; i < sizeof far / sizeof *far; i++) { TWO(E_ACCES, "read a block without a right", 1, far[i], page); TWO(E_ACCES, "write a block without a right", 2, far[i], page); }
  TWO(E_ACCES, "read what it may only write", 1, w.first, page); TWO(E_ACCES, "write what it may only read", 2, r.first, page);
  /* memory that is not its own, or not to be written; or the end lies behind it. A hole first would be a mistake of the system */
  uint64_t place[] = {0, 0x1000, 0x100000, 0x7FFFFE00, 0x7FFFFFFF, 0x8ABFFE01, 0x8AC00000, 0xFEE00000, 1ull << 32, (1ull << 32) + (uint64_t)page, 1ull << 47, 0xFFFF800000000000, ~0ull - 511, ~0ull};
  for (size_t i = 0; i < sizeof place / sizeof *place; i++) {
    TWO(E_FAULT, "read a block to a bad place", 1, r.first, place[i]); TWO(E_FAULT, "write a block from a bad place", 2, w.first, place[i]); TWO(E_FAULT, "print from a bad place", 3, place[i], 512); TWO(E_FAULT, "start a program from a bad place", 4, place[i], 0);
  }
  TWO(E_FAULT, "a block over the code", 1, r.first, 0x80000000); TWO(E_FAULT, "a block over its rights", 1, r.first, 0x801FF000); TWO(E_FAULT, "a block over its input", 1, r.first, 0x81000000);
  TWO(E_INVAL, "print too much", 3, page, 4097); TWO(E_FAULT, "print very much", 3, page, ~0ull); TWO(E_FAULT, "print, and the sum gets small", 3, page, -(uint64_t)page);
  uint64_t k[] = {6, 7, 80, 128, 255, 256 + 2, (1ull << 32) + 2, 1ull << 63, ~0ull}; for (size_t i = 0; i < sizeof k / sizeof *k; i++) TWO(E_NOSYS, "a request that does not exist", k[i], w.first, page);
  /* another program with more rights than its own */
  static const unsigned char end[] = {0x31, 0xC0, 0x31, 0xFF, 0xCD, 0x80};      /* finish(0) */
  Program p = {.code = end, .code_size = sizeof end, .input = page, .input_size = 0}; uint64_t s = 7; must(start_program(&p, &s) == YES && s == 0);
#define MORE(why, name, ...) do { Program q = p; __VA_ARGS__; refused(name, why, start_program(&q, 0)); } while (0)
  MORE(E_ACCES, "a program that reads more", q.reads = 1; q.read[0] = (Space){0, 1}); MORE(E_ACCES, "a program that writes more", q.writes = 1; q.write[0] = (Space){w.first, w.count + 1});
  MORE(E_ACCES, "a program that writes what we read", q.writes = 1; q.write[0] = r); MORE(E_ACCES, "a space whose end gets small", q.writes = 1; q.write[0] = (Space){w.first, -w.first});
  MORE(E_ACCES, "the second space is bad", q.writes = 2; q.write[0] = w; q.write[1] = (Space){1, 1}); MORE(E_BIG, "9 spaces", q.reads = 9); MORE(E_BIG, "very many spaces", q.reads = 1ull << 60);
  MORE(E_FAULT, "code that is not ours", q.code = (void *)0x100000); MORE(E_BIG, "too much code", q.code = (void *)0x88000000; q.code_size = 0x1FF001); MORE(E_BIG, "the sum gets small", q.code_size = ~0ull);
  say(bad ? "BAD\n" : "all refused\n"); finish(bad);
}
/* 16 MiB with `rep`, again and again, so that many interrupts come in the middle: then the counters, the other registers and each byte must be right */
static unsigned char copy[1 << 24];
static void rep(void) {
  uint64_t n = sizeof copy; for (uint64_t i = 0; i < n; i++) OUTPUT[i] = (unsigned char)(i * 167 >> 7);
  for (int k = 1; k <= 12; k++) {
    uint64_t c = n - (uint64_t)k, s = (uint64_t)OUTPUT + (uint64_t)k, d = (uint64_t)copy, bad_ = 0;
    __asm__ volatile("mov $0x1111, %%r8d\n mov $0x2222, %%r9d\n mov $0x3333, %%r15d\n movq %%r8, %%xmm5\n rep movsb\n movq %%xmm5, %%rax\n xor %%r8, %%rax\n mov %%rax, %3\n xor $0x1111, %%r8\n or %%r8, %3\n xor $0x2222, %%r9\n or %%r9, %3\n xor $0x3333, %%r15\n or %%r15, %3"
      : "+c"(c), "+S"(s), "+D"(d), "=&b"(bad_) :: "rax", "r8", "r9", "r15", "xmm5", "memory", "cc");
    must(c == 0 && bad_ == 0); must(s == (uint64_t)OUTPUT + n && d == (uint64_t)copy + n - (uint64_t)k); must(!memcmp(copy, OUTPUT + k, n - (uint64_t)k));
    c = n; d = (uint64_t)copy + n - 1; __asm__ volatile("std\n rep stosb\n cld" : "+c"(c), "+D"(d) : "a"(k) : "memory", "cc");      /* from the end to the beginning */
    must(c == 0 && d == (uint64_t)copy - 1); for (uint64_t i = 0; i < n; i++) must(copy[i] == k);
  }
  say("rep is right\n"); finish(0);
}
static uint64_t number(const char *s) { uint64_t n = 0; for (; *s; s++) { must(*s >= '0' && *s <= '9'); n = n * 10 + (uint64_t)(*s - '0'); } return n; }
static volatile int more = 1;
static int eat(int n) { volatile char b[4096]; b[0] = (char)n; return more ? eat(n + 1) + b[0] : 0; }
int main(int argc, char **argv) {
  must(argc >= 2); const char *w = argv[1]; uint64_t n = argc > 2 ? number(argv[2]) : 0;
#define IS(name) if (!strcmp(w, name))
#define DO(name, ...) IS(name) __asm__ volatile(__VA_ARGS__)
  struct __attribute__((packed)) { uint16_t size; uint64_t at; } t = {0xFFFF, (uint64_t)page};
  IS("asks") asks();
  /* privileged: 13 */
  DO("cli", "cli"); DO("sti", "sti"); DO("hlt", "hlt"); DO("in", "inb $0x64, %%al" ::: "rax"); DO("out", "outb %%al, $0x64" :: "a"(0xFE)); DO("out80", "outl %%eax, %%dx" :: "a"(0x80000000), "d"(0xCF8));
  DO("cr0", "mov %0, %%cr0" :: "r"(0x33ull)); DO("cr3", "mov %0, %%cr3" :: "r"(page)); DO("readcr3", "mov %%cr3, %%rax" ::: "rax"); DO("cr4", "mov %0, %%cr4" :: "r"(0ull)); DO("dr7", "mov %0, %%dr7" :: "r"(0ull));
  DO("rdmsr", "rdmsr" :: "c"(0xC0000080) : "rax", "rdx"); DO("wrmsr", "wrmsr" :: "c"(0xC0000082), "a"(page), "d"(0)); DO("lgdt", "lgdt %0" :: "m"(t)); DO("lidt", "lidt %0" :: "m"(t)); DO("ltr", "ltr %w0" :: "r"(0x28)); DO("invlpg", "invlpg %0" :: "m"(page)); DO("wbinvd", "wbinvd"); DO("clts", "clts"); DO("swapgs", "swapgs");
  /* the other gates, and other ways to ring 0 */
  IS("int") { must(n < 256);
    __asm__ volatile("lea 2f(%%rip), %%rax\n lea (%%rax,%0,8), %%rax\n jmp *%%rax\n .balign 8\n2: .set k, 0\n .rept 256\n .byte 0xCD, k\n jmp 3f\n .balign 8\n .set k, k + 1\n .endr\n3:" :: "r"(n) : "rax", "memory"); }
  DO("syscall", "syscall" ::: "rcx", "r11"); DO("sysenter", "sysenter"); DO("farcall", "lcall *%0" :: "m"(t)); DO("iret", "mov %%rsp, %%rax\n push $0\n push %%rax\n push $2\n push $8\n push %0\n iretq" :: "r"(&&here) : "rax", "memory"); DO("retf", "push $8\n push %0\n lretq" :: "r"(&&here));
  IS("sidt") { __asm__ volatile("sidt %0" : "=m"(t)); say("sidt says "); say_number((int64_t)t.at); say("\n"); n = t.at; w = "jump"; }
  /* memory that is not its own */
  IS("jump") { ((void (*)(void))n)(); }
  IS("look") { say_number(*(volatile unsigned char *)n); say("\n"); }
  IS("poke") *(volatile unsigned char *)n = 0x90;
  IS("rights") ((volatile Rights *)RIGHTS)->writes = 8;
  /* over the border of its memory with `rep`: 100 bytes are its own, the others are not */
  uint64_t c = 200, s = (uint64_t)page, d = 0x8AC00000 - 100;
  IS("repmovs") __asm__ volatile("rep movsb" : "+c"(c), "+S"(s), "+D"(d) :: "memory");
  IS("repstos") __asm__ volatile("rep stosb" : "+c"(c), "+D"(d) : "a"(0x90) : "memory");
  IS("repread") __asm__ volatile("rep movsb" : "+c"(c), "+S"(d), "+D"(s) :: "memory");
  IS("repdown") { d = 0x80000000 + 99; __asm__ volatile("std\n rep stosb\n cld" : "+c"(c), "+D"(d) : "a"(0x90) : "memory", "cc"); }
  IS("rep") rep();
  IS("data") { page[0] = 0xC3; ((void (*)(void))page)(); }      /* code in the work memory */
  IS("stack") say_number(eat(0));
  IS("loop") for (;;) __asm__ volatile("");
  IS("loud") for (;;) print_part(".", 1);
here: say("STILL HERE\n"); return 3;
}
