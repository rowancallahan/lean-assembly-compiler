// SPDX-License-Identifier: GPL-2.0-only
/* The table inside the sandbox: its host functions with the sandbox's requests (guest/guest.h). NOT YET RUN in the sandbox.
   `table_box_init` gives the table the first space that may be read, as a FAT32 volume; the areas for brk and mmap are the caller's.
   The sandbox has no request for the FS base: a C library must keep its thread pointer elsewhere. */
#include "guest.h"
#include "table.h"
void table_box_init(unsigned char *brk, long brk_len, unsigned char *map, long map_len) {
  struct table_setup s = { .brk = brk, .brk_len = brk_len, .map = map, .map_len = map_len };
  if (RIGHTS->reads) { s.disk_first = RIGHTS->read[0].first; s.disk_count = RIGHTS->read[0].count; }
  table_init(&s);
}
long host_write(int fd, const void *p, long n) {     /* the sandbox has one output; 4096 bytes at most in a request */
  (void)fd; for (long done = 0; done < n;) { long k = n - done < 4096 ? n - done : 4096; long r = print_part((const char *)p + done, k); if (r) return done ? done : r; done += k; }
  return n;
}
_Noreturn void host_exit(int status) { finish(status); }
long host_read_block(unsigned long long block, void *to) { return read_block(block, to); }
long host_set_fs(unsigned long base) { (void)base; return -38; }
long host_random(void *to, long n) {
  for (long i = 0; i < n; i++) { unsigned long long r; unsigned char ok; __asm__ volatile("rdrand %0; setc %1" : "=r"(r), "=qm"(ok) : : "cc"); if (!ok) return -11; ((unsigned char *)to)[i] = r; }
  return n;
}
