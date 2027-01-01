/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   Linked to each program: from the first instruction to musl's start. After guest/guest.c. */
#include "guest.h"
__asm__(".section .start, \"ax\"\n.globl _start\n_start:\n  jmp lb_begin\n.text");
int strncmp(const char *, const char *, size_t); void lb_box_init(const char *const *, int); long lb_random(void *, long); int main(int, char **, char **); int __libc_start_main(int (*)(int, char **, char **), int, char **, void (*)(void), void (*)(void), void (*)(void));
void _init(void) {} void _fini(void) {}
__attribute__((used, noinline)) static _Noreturn void run_libc(const char *typed, size_t n) {
  char words[n + 1]; memcpy(words, typed, n); words[n] = 0;      /* LeanBox gives the words read only; a program of Linux may write into them */
  char *word = words;
  int count = 1; for (size_t i = 0; i < n; i++) count += !words[i];
  long v[count + 8]; static unsigned char seed[16]; char **argv = (char **)v; argv[0] = NAME;
  for (int i = 1; i < count; i++) { argv[i] = word; word += strlen(word) + 1; }
  long *x = v + count; *x++ = 0; *x++ = 0; *x++ = 6; *x++ = 4096; if (lb_random(seed, 16) == 16) { *x++ = 25; *x++ = (long)seed; } *x++ = 0; *x++ = 0;     /* argv ends, no environment, AT_PAGESZ, AT_RANDOM (random.c), AT_NULL */
  static const char *keep[9]; int nkeep = 0;
#ifdef LB_MEMFILES      /* leading words --keep=NAME=/wN are the library's, not the program's */
  while (count > 1 && nkeep < 9 && !strncmp(argv[1], "--keep=", 7)) { keep[nkeep++] = argv[1] + 7; for (int i = 1; i < count; i++) argv[i] = argv[i + 1]; count--; }
#endif
  lb_box_init(keep, nkeep); __libc_start_main(main, count, argv, _init, _fini, 0); __builtin_trap();
}
__asm__(".text\nlb_begin:\n  movabs $data_from, %rax\n  movabs $data_to, %rdx\n  movabs $data_size, %rcx\n1: test %rcx, %rcx\n  jz 2f\n  mov -1(%rax,%rcx), %bl\n  mov %bl, -1(%rdx,%rcx)\n  dec %rcx\n  jmp 1b\n2: and $-16, %rsp\n  call run_libc\n  ud2");
