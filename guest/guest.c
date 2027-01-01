/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   Linked to each program: from the first instruction to `main`, and the helpers of guest.h. */
#include "guest.h"
/* The system gives: rdi the typed words, a 0 behind each; rsi their length; rsp the end of the work memory. All memory but code and input is zero, so .bss needs nothing; .data is copied from the file */
__asm__(".section .start, \"ax\"\n.globl _start\n_start:\n  jmp guest_begin\n.text");
int main(int argc, char **argv);
__attribute__((used, noinline)) static _Noreturn void run(char *words, size_t n) {
  int count = 1; for (size_t i = 0; i < n; i++) count += !words[i];
  char *argv[count + 1]; argv[0] = "guest"; argv[count] = 0;      /* the system does not say what the file is called */
  for (int i = 1; i < count; i++) { argv[i] = words; words += strlen(words) + 1; }
  finish(main(count, argv));
}
/* data_from, data_to and data_size come from guest.ld */
__asm__(".text\nguest_begin:\n  movabs $data_from, %rax\n  movabs $data_to, %rdx\n  movabs $data_size, %rcx\n1: test %rcx, %rcx\n  jz 2f\n  mov -1(%rax,%rcx), %bl\n  mov %bl, -1(%rdx,%rcx)\n  dec %rcx\n  jmp 1b\n2: and $-16, %rsp\n  call run\n  ud2");
void print(const void *p, size_t n) {
  const char *c = p; while (n) { size_t k = n < 4096 ? n : 4096; if (print_part(c, k) != YES) finish(1); c += k; n -= k; }
}
void say(const char *text) { print(text, strlen(text)); }
void say_number(int64_t n) {
  char b[20]; int i = 20; uint64_t u = n < 0 ? -(uint64_t)n : (uint64_t)n;
  do b[--i] = '0' + u % 10; while (u /= 10);
  if (n < 0) say("-");
  print(b + i, 20 - i);
}
_Noreturn void must_failed(const char *what, const char *file, int line) { say(file); say(":"); say_number(line); say(": not true: "); say(what); say("\n"); finish(1); }
/* a compiler may call these four although nobody wrote it down */
void *memcpy(void *restrict to, const void *restrict from, size_t n) { return memmove(to, from, n); }
void *memmove(void *to, const void *from, size_t n) {
  unsigned char *t = to; const unsigned char *f = from;
  if (t < f) for (size_t i = 0; i < n; i++) t[i] = f[i]; else while (n--) t[n] = f[n];
  return to;
}
void *memset(void *to, int c, size_t n) { unsigned char *t = to; while (n--) *t++ = (unsigned char)c; return to; }
int memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *x = a, *y = b; for (; n; n--, x++, y++) if (*x != *y) return *x - *y;
  return 0;
}
size_t strlen(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
int strcmp(const char *a, const char *b) { while (*a && *a == *b) a++, b++; return (unsigned char)*a - (unsigned char)*b; }
