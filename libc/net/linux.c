// SPDX-License-Identifier: GPL-2.0-only
/* TEST ONLY: the program of the box as a program of Linux. The table's host functions with real system calls; the wire is a tap device that the parent gives as descriptor 3.
   Nothing of Linux's network is used: the program's sockets are sock.c's, as in the box. */
#include <stddef.h>
#include "sock.h"
static long real(long n, long a, long b, long c, long d, long e) {
  register long r10 __asm__("r10") = d, r8 __asm__("r8") = e; long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8) : "rcx", "r11", "memory"); return r;
}
/* the files that the program has made in memory go to descriptor 5, for the tests */
static void give(const void *p, long n) { while (n > 0) { long r = real(1, 5, (long)p, n, 0, 0); if (r <= 0) return; p = (const char *)p + r; n -= r; } }
/* a keyboard, if standard input is a terminal (links): the next byte, or -1 when `ms` have passed */
static long key(long ms) {
  struct { int fd; short events, revents; } p = { 0, 1, 0 };
  long r = real(7, (long)&p, 1, ms, 0, 0); if (r < 0) lb_host_exit(99);
  if (!r) return -1;
  unsigned char c; if (real(0, 0, (long)&c, 1, 0, 0) != 1) lb_host_exit(99); return c;
}
static unsigned char map[64 << 20] __attribute__((aligned(4096))), memory[15 << 20];
long lb_host_write(int fd, const void *p, long n) { return real(1, fd, (long)p, n, 0, 0); }
_Noreturn void lb_host_exit(int status) { lb_files_give(give); for (;;) real(231, status, 0, 0, 0, 0); }
/* a disk: a FAT32 image that the parent gives as descriptor 4; without one, no blocks */
long lb_host_read_block(unsigned long long b, void *to) { return real(17, 4, (long)to, 512, b * 512, 0) == 512 ? 0 : -13; }
long lb_host_write_block(unsigned long long b, const void *from) { (void)b; (void)from; return -13; }
long lb_host_flush(void) { return 0; }
long lb_host_set_fs(unsigned long base) { (void)base; return -38; }
long lb_host_random(void *to, long n) { return real(318, (long)to, n, 0, 0, 0); }
static void wire_send(const void *f, long n) { if (real(1, 3, (long)f, n, 0, 0) != n) lb_host_exit(99); }
static long wire_receive(void *f, long room, long ms) {
  struct { int fd; short events, revents; } p = { 3, 1, 0 };
  long r = real(7, (long)&p, 1, ms, 0, 0); if (r < 0) lb_host_exit(99);
  if (!r) return 0;
  r = real(0, 3, (long)f, room, 0, 0); if (r <= 0) lb_host_exit(99); return r;
}
static const struct lb_wire wire = { { 2, 0, 0, 0, 0, 15 }, wire_send, wire_receive };
int main(int, char **, char **); int __libc_start_main(int (*)(int, char **, char **), int, char **, void (*)(void), void (*)(void), void (*)(void));
void _init(void) {} void _fini(void) {}
__attribute__((used)) static _Noreturn void begin(const long *stack) {
  long argc = stack[0]; char *const *argv = (char *const *)(stack + 1);
  long v[300]; if (argc > 256) lb_host_exit(99);      /* on the stack: musl takes the place of auxv for the stack's top */
  const char *name = argv[0]; for (const char *p = name; *p; p++) if (*p == '/') name = p + 1;
  int ping = name[0] == 'p' && name[1] == 'i' && name[2] == 'n' && name[3] == 'g' && !name[4];
  long n = 0; v[n++] = (long)argv[0]; if (ping) { v[n++] = (long)"-s"; v[n++] = (long)"0"; }      /* no data: busybox ping then prints no time=, and the library has no clock to print one with. A later -s wins, and its times are wrong */
  for (long i = 1; i < argc; i++) v[n++] = (long)argv[i]; argc = n; v[n++] = 0; v[n++] = 0; v[n++] = 6; v[n++] = 4096; v[n++] = 0; v[n++] = 0;      /* as in the box: no environment, no vDSO */
  struct table_setup s = { .stack = (unsigned char *)stack - (8 << 20), .stack_len = (8 << 20) + 65536, .map = map, .map_len = sizeof map, .tty = 1, .mem = memory, .mem_len = sizeof memory };
  long size = real(8, 4, 0, 2, 0, 0); if (size > 0) { s.disk_count = size / 512; s.nread = 1; s.read[0] = (struct table_space){ 0, size / 512 }; }
  char tio[64]; int links = name[0] == 'l' && name[1] == 'i' && name[2] == 'n' && name[3] == 'k' && name[4] == 's' && !name[5];
  if (links && !real(16, 0, 0x5401, (long)tio, 0, 0)) s.key = key;      /* the harness has made the terminal raw */
  lb_net_setup(&s, &wire); lb_table_init(&s);
  __libc_start_main(main, argc, (char **)v, _init, _fini, 0); __builtin_trap();
}
__asm__(".globl _start\n_start:\n  mov %rsp, %rdi\n  and $-16, %rsp\n  call begin\n  ud2");
