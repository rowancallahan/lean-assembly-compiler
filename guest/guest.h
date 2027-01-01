/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   For C programs that run in the sandbox: its six requests, and a few helpers. No libc. See README.md. */
#ifndef GUEST_H
#define GUEST_H
#include <stddef.h>
#include <stdint.h>
typedef struct { uint64_t first, count; } Space;                 /* blocks of 512 bytes, counted from the start of the disk */
typedef struct { uint64_t reads, writes; Space read[8], write[8]; } Rights;
#define RIGHTS ((const Rights *)0x801FF100)                      /* what was typed as r: and w: */
#define OUTPUT ((unsigned char *)0x82000000)                     /* 16 MiB of memory for anything; all zero at the start */
enum { YES = 0, E_BIG = -7, E_AGAIN = -11, E_ACCES = -13, E_FAULT = -14, E_INVAL = -22, E_NOSYS = -38, E_IO = -5 };      /* the answers, with the numbers of Linux (errno, negative); SANDBOX.md */
/* the request k; only rax changes, and rdx for request 4 */
static inline int64_t request(uint64_t k, uint64_t a, uint64_t b, uint64_t *status) {
  uint64_t d = 0; __asm__ volatile("int $0x80" : "+a"(k), "+d"(d) : "D"(a), "S"(b) : "memory", "cc"); if (status) *status = d; return (int64_t)k;
}
static inline _Noreturn void finish(int status) { for (;;) request(0, (uint64_t)status, 0, 0); }
static inline int64_t read_block(uint64_t block, void *to) { return request(1, block, (uint64_t)to, 0); }
static inline int64_t write_block(uint64_t block, const void *from) { return request(2, block, (uint64_t)from, 0); }
static inline int64_t print_part(const void *p, size_t n) { return request(3, (uint64_t)p, n, 0); }      /* at most 4096 bytes */
typedef struct { const void *code; uint64_t code_size; const void *input; uint64_t input_size; uint64_t reads, writes; Space read[8], write[8]; } Program;
_Static_assert(sizeof(Program) == 304 && sizeof(Rights) == 272, "as the system reads it");
static inline int64_t start_program(const Program *p, uint64_t *status) { return request(4, (uint64_t)p, 0, status); }      /* waits for its end; status 256: it was stopped */
static inline int64_t flush(void) { return request(5, 0, 0, 0); }
/* guest.c. A program with a mistake shall end at once and visibly: `must` prints the place and finishes with status 1 */
void print(const void *p, size_t n);
void say(const char *text);
void say_number(int64_t n);
_Noreturn void must_failed(const char *what, const char *file, int line);
#define must(c) ((c) ? (void)0 : must_failed(#c, __FILE_NAME__, __LINE__))
void *memcpy(void *restrict to, const void *restrict from, size_t n);
void *memmove(void *to, const void *from, size_t n);
void *memset(void *to, int c, size_t n);
int memcmp(const void *a, const void *b, size_t n);
size_t strlen(const char *s);
int strcmp(const char *a, const char *b);
#endif
