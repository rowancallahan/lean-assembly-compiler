// SPDX-License-Identifier: GPL-2.0-only
/* busybox vi, unchanged, as a program of the box: the terminal of term.c behind the library's table. Untrusted.
   THE SYSTEM HAS NO REQUEST FOR KEYS OR THE SCREEN YET. Until it has: the keys are a script (the last space of r:, up to a byte 0; the byte 0x80: a time has passed with no key),
   and at the end of the script the screen is printed and the program ends. Only key() and shown() change when the requests are there. */
#include <string.h>
#include "guest.h"
#include "table.h"
#include "term.h"
enum { ROWS = 24, COLS = 80 };      /* one line is the system's */
static struct term screen; static unsigned char script[4096]; static long at, answered; static const char *reply;
static const char example[] = "This is the built-in example text of vi in the box.\nMove with h j k l, change with i x dd, leave with :q!\nThere is no right to save.\n";
static const struct table_file files[] = { { "example.txt", (const unsigned char *)example, sizeof example - 1 } };
/* guest.h's helpers are in guest.c, which is not linked beside musl */
static void text(const char *w) { print_part(w, strlen(w)); }
static void number(int v) { char d[12]; int n = sizeof d; do d[--n] = '0' + v % 10; while (v /= 10); print_part(d + n, sizeof d - n); }
#define sure(c) ((c) ? (void)0 : (text("vi_host.c: not so: " #c "\n"), finish(1)))
static void shown(void) {
  static char line[COLS + 1];
  for (int r = 0; r < ROWS; r++) { int n = 0; for (int c = 0; c < COLS; c++) { line[c] = screen.cells[r][c].letter; if (line[c] != ' ') n = c + 1; } line[n] = '\n'; sure(!print_part(line, n + 1)); }
  text("cursor "); number(screen.row); text(" "); number(screen.col); text(" unknown "); number(screen.unknown); text("\n");
}
static long key(long ms) {
  static char where[16] = "\x1b[24;80R";
  if (screen.asked > answered) { answered++; reply = where; }      /* ESC [ 6 n: where is the cursor, after it was sent to the last cell */
  if (reply && *reply) return (unsigned char)*reply++;
  while (script[at] == 0x80) { at++; if (ms >= 0) return -1; }
  if (!script[at]) { shown(); finish(0); }
  return script[at++];
}
static long out(const void *p, long n) { term_write(&screen, p, n); return n; }
void lb_program_setup(struct table_setup *s) {
  sure(RIGHTS->reads > 0); const Space *keys = &RIGHTS->read[RIGHTS->reads - 1]; sure(keys->count * 512 <= sizeof script);
  for (uint64_t i = 0; i < keys->count; i++) sure(!read_block(keys->first + i, script + 512 * i));
  sure(!script[sizeof script - 1]); term_init(&screen, ROWS, COLS);
  s->key = key; s->out = out; s->rows = ROWS; s->cols = COLS; s->files = files; s->nfiles = 1;
}
char *__real_strerror(int e);
char *__wrap_strerror(int e) { return e == 30 ? "no right to save" : __real_strerror(e); }      /* EROFS: what vi says when it may not save */
