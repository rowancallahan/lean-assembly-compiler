// SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/* ONE TABLE of answers to Linux's x86-64 system calls, for rebuilt programs (a C library calls `answer`) and for unchanged ones (a trap calls it). Untrusted code in the box; nothing is proved.
   From SONNET-LINUX-ADAPTER's table (keep_round1_linuxmap aba48b02d) and libc/table.c's names; one file for both ways.
   Names: first a list in memory; /rN the text in the Nth space of r: up to the first byte 0; /block/N one block; /wN text written into the Nth space of w: ;
   then a FAT32 volume in the first space of r: , read only. Standard input: the list's `in`, or the text of /r0 if that space is no volume. No C library. Build table.c with -ffreestanding -fno-builtin -fno-stack-protector -mgeneral-regs-only -fno-tree-loop-distribute-patterns.
   Memory of the program is not checked: table and program share it, a bad pointer faults. One thread. */
#ifndef TABLE_H
#define TABLE_H
struct table_file { const char *name; const unsigned char *data; long size; };     /* name without a leading / */
struct table_space { unsigned long long first, count; };
struct table_setup {
  const struct table_file *files; long nfiles;
  unsigned long long disk_first, disk_count;      /* the FAT32 volume; count 0: no disk */
  long nread, nwrite; struct table_space read[8], write[8];   /* for /rN and /wN */
  int tty;                                        /* 1 and 2 are a screen: a C library then gives out line by line */
  const unsigned char *in; long in_size;          /* standard input */
  long (*key)(long ms);                           /* a keyboard, if not 0: standard input is then a terminal. The next byte, or -1: `ms` have passed (ms < 0: wait for ever) */
  long (*out)(const void *p, long n);             /* if not 0: what is written to 1 and 2 goes here, not to lb_host_write */
  int rows, cols;                                 /* of the screen; 0: 25 by 80 */
  long (*net)(long number, long a, long b, long c, long d, long e, long f);   /* if not 0: net/sock.c. The calls of sockets, the clock and the alarm; `a` is its socket, not the descriptor */
  unsigned char *brk; long brk_len;               /* all zero, for brk */
  unsigned char *map; long map_len;               /* all zero, at a multiple of 4096, for mmap */
  unsigned char *mem; long mem_len;               /* if not 0: files in memory (memfiles.c) may be made, and their contents lie here */
  const char *const *keep; int nkeep;             /* "NAME=/wN", at most 8: at exit the file NAME in memory is written into the Nth space of w: */
  unsigned char *stack; long stack_len;           /* where the stack may be: a C library finds its size by asking mremap */
};
void lb_files_give(void (*give)(const void *p, long n));      /* the files in memory: name, 0, size in decimal, 0, bytes, and so on */
void lb_table_init(const struct table_setup *s);     /* once, before the first `lb_answer`; `s` is copied, what it points to is not */
/* Linux's call `number` with its six arguments; the result as Linux gives it (negative: errno). An unknown call: a line on the messages, and -ENOSYS */
long lb_answer(long number, long a, long b, long c, long d, long e, long f);
/* supplied by whoever the table runs in: host_box.c in the sandbox, adapter.c on Linux */
long lb_host_write(int fd, const void *p, long n);   /* fd 1 or 2; how many bytes, or negative */
_Noreturn void lb_host_exit(int status);
long lb_host_read_block(unsigned long long block, void *to);   /* 512 bytes; 0, or negative (-13: no right) */
long lb_host_write_block(unsigned long long block, const void *from);   /* the same */
long lb_host_flush(void);
long lb_host_set_fs(unsigned long base);             /* the FS base; 0, or negative */
long lb_host_random(void *to, long n);               /* n, or negative */
#endif
