// SPDX-License-Identifier: GPL-2.0-only
/* busybox vi, unchanged, as a program of the box: the terminal of term.c behind the library's table. Untrusted.
   Keys and screen by the requests of level/KEYS.md (keep_round1_sandbox): 6 waits for a key, 7 draws letters of one colour. THE SYSTEM HAS NOT BUILT THEM YET: what is built with
   -DKEY_SCRIPT answers them itself, as the plan says: the keys are a script (the last space of r:, up to a byte 0; 0x80: a time has passed; 27: Esc; 0x81 to 0x84: the arrows),
   the screen has 25 rows of 80, and at the end of the script the picture is printed. That is all that the two builds do not share. */
#include <string.h>
#include "guest.h"
#include "table.h"
#include "term.h"
enum { NORMAL = 7, REVERSE = 7 * 16 };      /* UEFI's attribute: the letter + 16 * the background */
static struct term screen; static long answered; static const char *reply;
static void fail(const char *what);
static const char example[] = "This is the built-in example text of vi in the box.\nMove with h j k l, change with i x dd, leave with :q!\nThere is no right to save.\n";
static const struct table_file files[] = { { "example.txt", (const unsigned char *)example, sizeof example - 1 } };
#define sure(c) ((c) ? (void)0 : fail("vi_host.c: not so: " #c))
#ifdef KEY_SCRIPT
enum { ROWS = 23, COLS = 80 };
static struct term_cell picture[ROWS][COLS]; static long cursor_row, cursor_col; static unsigned char script[4096]; static long at;
static void say_line(const char *p, long n) { print_part(p, n); print_part("\n", 1); }
static void number(long v) { char d[24]; int n = sizeof d; do d[--n] = '0' + v % 10; while (v /= 10); print_part(d + n, sizeof d - n); }
static void printed(void) {
  static char line[COLS];
  for (int r = 0; r < ROWS; r++) {
    for (int c = 0; c < COLS; c++) line[c] = picture[r][c].letter; say_line(line, COLS);
    for (int c = 0; c < COLS; c++) line[c] = '0' + (picture[r][c].reverse == REVERSE); say_line(line, COLS);
  }
  print_part("cursor ", 7); number(cursor_row); print_part(" ", 1); number(cursor_col); print_part("\n", 1);
}
static long ask(long k, long a, long b, long *d, long colour) {
  if (k == 6) {
    if (a < 0 || a > 10000) return -22;
    if (!script[at]) { printed(); finish(0); }
    unsigned c = script[at++]; if (c == 0x80) return 0;
    *d = c == 27 ? 0x17 : c >= 0x81 && c <= 0x84 ? c - 0x80 : (long)c << 16; return 1;
  }
  long row = *d % 65536, col = *d / 65536; const unsigned char *letters = (const void *)a;
  if (k != 7) return -38;
  if (row >= ROWS || col + b > COLS || colour > 127) return -22;
  for (long i = 0; i < b; i++) if (letters[i] < 32 || letters[i] > 126) return -22;
  for (long i = 0; i < b; i++) picture[row][col + i] = (struct term_cell){ letters[i], (unsigned char)colour };
  cursor_row = row; cursor_col = col + b; if (!b) *d = ROWS + 65536 * COLS; return 0;
}
static void fail(const char *what) { say_line(what, strlen(what)); finish(1); }
static void script_read(void) {
  if (!RIGHTS->reads) finish(2); const Space *keys = &RIGHTS->read[RIGHTS->reads - 1]; if (keys->count * 512 > sizeof script) finish(2);
  for (uint64_t i = 0; i < keys->count; i++) if (read_block(keys->first + i, script + 512 * i)) finish(2);
  if (script[sizeof script - 1]) finish(2);
}
#else
static long ask(long k, long a, long b, long *d, long colour) {
  register long r8 __asm__("r8") = colour; __asm__ volatile("int $0x80" : "+a"(k), "+d"(*d) : "D"(a), "S"(b), "r"(r8) : "memory", "cc"); return k;
}
/* the system refuses to print in a command with screen:, and clears the screen at the end: so the words are drawn, and stay until a key */
static void fail(const char *what) { long d = 0; ask(7, (long)what, strlen(what), &d, REVERSE); while (ask(6, 10000, 0, &d, 0) == 0) ; finish(1); }
static void script_read(void) {}
#endif
static int rows, cols; static struct term_cell drawn[TERM_MAX_ROWS][TERM_MAX_COLS];      /* what the system shows; a letter 0: not known */
static void draw(void) {      /* the rows that differ, a request for each run of one colour; then the cursor */
  static unsigned char run[TERM_MAX_COLS];
  for (int r = 0; r < rows; r++) {
    int from = cols, to = 0;
    for (int c = 0; c < cols; c++) if (screen.cells[r][c].letter != drawn[r][c].letter || screen.cells[r][c].reverse != drawn[r][c].reverse) { if (c < from) from = c; to = c + 1; drawn[r][c] = screen.cells[r][c]; }
    for (int c = from, n; c < to; c += n) {
      for (n = 0; c + n < to && screen.cells[r][c + n].reverse == screen.cells[r][c].reverse; n++) run[n] = screen.cells[r][c + n].letter;      /* term.c keeps only 32 to 126 */
      long d = r + 65536L * c; sure(!ask(7, (long)run, n, &d, screen.cells[r][c].reverse ? REVERSE : NORMAL));
    }
  }
  long d = screen.row + 65536L * (screen.col < cols ? screen.col : cols - 1); sure(!ask(7, 0, 0, &d, NORMAL));
}
/* a key of UEFI as the bytes that a terminal sends; 0 if there are none */
static const char *bytes_of(long key) {
  static char one[2]; unsigned scan = key & 0xFFFF, letter = key >> 16 & 0xFFFF;
  if (letter) { one[0] = letter < 256 ? letter : '?'; return one; }
  static const char *const of[] = { 0, "\x1b[A", "\x1b[B", "\x1b[C", "\x1b[D", "\x1b[H", "\x1b[F", 0, "\x1b[3~", "\x1b[5~", "\x1b[6~" };
  return scan == 0x17 ? "\x1b" : scan < sizeof of / sizeof *of ? of[scan] : 0;
}
static long key(long ms) {      /* the next byte, or -1: ms have passed; ms < 0: wait for ever, in waits of 10 s, which is what the system allows */
  static char where[24];
  if (screen.asked > answered) { answered++; reply = where; strcpy(where, "\x1b[23;80R"); where[2] = '0' + rows / 10; where[3] = '0' + rows % 10; }      /* ESC [ 6 n */
  if (reply && *reply) return (unsigned char)*reply++;
  draw();
  for (;;) {
    long t = ms < 0 || ms > 10000 ? 10000 : ms, d = 0, r = ask(6, t, 0, &d, 0); sure(r == 0 || r == 1);
    if (r) { const char *b = bytes_of(d); if (!b) continue; reply = b + 1; return (unsigned char)*b; }
    if (ms >= 0) { ms -= t; if (ms <= 0) return -1; }
  }
}
static long out(const void *p, long n) { term_write(&screen, p, n); return n; }
void lb_program_setup(struct table_setup *s) {
  script_read(); long d = 0; sure(!ask(7, 0, 0, &d, NORMAL)); rows = d % 65536; cols = d / 65536; sure(rows > 0 && rows <= TERM_MAX_ROWS && cols >= 40 && cols <= TERM_MAX_COLS);
  term_init(&screen, rows, cols);
  s->key = key; s->out = out; s->rows = rows; s->cols = cols; s->files = files; s->nfiles = 1;
}
char *__real_strerror(int e);
char *__wrap_strerror(int e) { return e == 30 ? "no right to save" : __real_strerror(e); }      /* EROFS: what vi says when it may not save */
