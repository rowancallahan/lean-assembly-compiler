// SPDX-License-Identifier: GPL-2.0-only
/* ONE TABLE of answers to Linux's x86-64 system calls, for rebuilt programs (a C library calls `answer`) and for unchanged ones (a trap calls it). Untrusted code in the box; nothing is proved.
   Files are read only: first a list in memory, then a FAT32 volume in disk blocks. No C library. Build table.c with -ffreestanding -fno-builtin -fno-stack-protector -mgeneral-regs-only -fno-tree-loop-distribute-patterns.
   Memory of the program is not checked: table and program share it, a bad pointer faults. One thread. */
#ifndef TABLE_H
#define TABLE_H
struct table_file { const char *name; const unsigned char *data; long size; };     /* name without a leading / */
struct table_setup {
  const struct table_file *files; long nfiles;
  unsigned long long disk_first, disk_count;      /* the FAT32 volume; count 0: no disk */
  const unsigned char *in; long in_size;          /* standard input */
  unsigned char *brk; long brk_len;               /* all zero, for brk */
  unsigned char *map; long map_len;               /* all zero, at a multiple of 4096, for mmap */
};
void table_init(const struct table_setup *s);     /* once, before the first `answer`; `s` is copied, what it points to is not */
/* Linux's call `number` with its six arguments; the result as Linux gives it (negative: errno). An unknown call: a line on the messages, and -ENOSYS */
long answer(long number, long a, long b, long c, long d, long e, long f);
/* supplied by whoever the table runs in: host_box.c in the sandbox, adapter.c on Linux */
long host_write(int fd, const void *p, long n);   /* fd 1 or 2; how many bytes, or negative */
_Noreturn void host_exit(int status);
long host_read_block(unsigned long long block, void *to);   /* 512 bytes; 0, or negative (-13: no right) */
long host_set_fs(unsigned long base);             /* the FS base; 0, or negative */
long host_random(void *to, long n);               /* n, or negative */
#endif
