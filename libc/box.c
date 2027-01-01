/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   The table's host functions with the sandbox's requests (guest/guest.h). From SONNET-LINUX-ADAPTER's host_box.c. Untrusted. */
#include "guest.h"
#include "table.h"
__attribute__((weak)) void lb_program_setup(struct table_setup *s) { (void)s; }      /* a program that has more: term/vi_host.c */
void lb_box_init(const char *const *keep, int nkeep) {
  extern char all_end[];      /* libc.ld: behind the last variable. From there to the stack all is free and zero; and so are the 16 MiB at OUTPUT */
  unsigned char *from = (unsigned char *)(((uintptr_t)all_end + 4095) & ~(uintptr_t)4095);
  struct table_setup s = { .stack = (unsigned char *)0x8AB00000, .stack_len = 1 << 20, .map = from, .map_len = (unsigned char *)0x8AB00000 - from, .brk = OUTPUT, .brk_len = 16 << 20, .tty = 1, .nread = (long)RIGHTS->reads, .nwrite = (long)RIGHTS->writes, .keep = keep, .nkeep = nkeep };
  for (uint64_t i = 0; i < RIGHTS->reads; i++) s.read[i] = (struct table_space){ RIGHTS->read[i].first, RIGHTS->read[i].count };
  for (uint64_t i = 0; i < RIGHTS->writes; i++) s.write[i] = (struct table_space){ RIGHTS->write[i].first, RIGHTS->write[i].count };
  if (s.nread) { s.disk_first = s.read[0].first; s.disk_count = s.read[0].count; }
#ifdef LB_MEMFILES      /* leanbox-cc --memfiles: files in memory (memfiles.c), 15 MiB of the 16 at OUTPUT */
  s.brk_len = 1 << 20; s.mem = OUTPUT + (1 << 20); s.mem_len = 15 << 20;
#endif
  lb_program_setup(&s);
  lb_table_init(&s);
}
long lb_host_write(int fd, const void *p, long n) {     /* the sandbox has one output; 4096 bytes at most in a request */
  (void)fd; for (long done = 0; done < n;) { long k = n - done < 4096 ? n - done : 4096; long r = print_part((const char *)p + done, k); if (r) return done ? done : r; done += k; }
  return n;
}
_Noreturn void lb_host_exit(int status) { finish(status); }
long lb_host_read_block(unsigned long long block, void *to) { return read_block(block, to); }
long lb_host_write_block(unsigned long long block, const void *from) { return write_block(block, from); }
long lb_host_flush(void) { return flush(); }
long lb_host_set_fs(unsigned long base) { (void)base; return -38; }
/* getrandom, getentropy, /dev/urandom: from random.c. The warning is said once by a program that asks */
long lb_random(void *to, long n);
long lb_host_random(void *to, long n) {
  static int said; static const char line[] = "MUST FIX BEFORE SHIPPING: random numbers from one source only, not for real keys\n";
  if (!said) { said = 1; lb_host_write(2, line, sizeof line - 1); }
  return lb_random(to, n);
}
