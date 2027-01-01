// SPDX-License-Identifier: GPL-2.0-only
/* TRIAL, not part of any test: keys by the sandbox's request 6 (keep_round1_sandbox 713c4e784, not proved yet), output by print, no screen. For MicroPython's prompt; vi with it only shows
   that its keys and waits arrive. print shows a byte that is no visible letter as \xNN: what moves the cursor back (Backspace, the arrows) needs the screen. Ctrl+C is the system's: it ends the command. */
#include "guest.h"
#include "table.h"
static long wait_key(long ms, long *d) { long k = 6; __asm__ volatile("int $0x80" : "+a"(k), "=d"(*d) : "D"(ms) : "memory", "cc"); return k; }
static long key(long ms) {      /* the next byte, or -1: ms have passed; ms < 0: wait for ever, in waits of 10 s, which is what the system allows */
  static const char *rest = ""; static char one[2];
  if (*rest) return (unsigned char)*rest++;
  for (;;) {
    long t = ms < 0 || ms > 10000 ? 10000 : ms, d = 0, r = wait_key(t, &d);
    if (r == 0) { if (ms >= 0 && (ms -= t) <= 0) return -1; continue; }
    if (r != 1) { print_part("keys: type `keys:` before the name\n", 35); finish(1); }
    unsigned scan = d & 0xFFFF, letter = d >> 16 & 0xFFFF;
    static const char *const of[] = { 0, "\x1b[A", "\x1b[B", "\x1b[C", "\x1b[D", "\x1b[H", "\x1b[F", 0, "\x1b[3~", "\x1b[5~", "\x1b[6~" };
    one[0] = letter < 256 ? letter : '?'; rest = letter ? one : scan == 0x17 ? "\x1b" : scan < sizeof of / sizeof *of && of[scan] ? of[scan] : "";
    if (*rest) return (unsigned char)*rest++;
  }
}
static long out(const void *p, long n) {      /* without the returns: print knows only line feeds */
  const char *s = p; long a = 0;
  for (long i = 0; i <= n; i++) if (i == n || s[i] == '\r') { for (long k; a < i; a += k) { k = i - a < 4096 ? i - a : 4096; if (print_part(s + a, k)) return -5; } a = i + 1; }
  return n;
}
void lb_program_setup(struct table_setup *s) { s->key = key; s->out = out; }
