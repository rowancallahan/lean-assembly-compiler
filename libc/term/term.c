/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   See term.h. The sequences: ESC [ r;c H, ESC [ H, ESC [ J, ESC [ K, ESC [ m, ESC [ 7 m, ESC [ ? 1049 h and l, ESC [ 6 n (counted in `asked`), ESC [ n C and D; carriage return, line feed, backspace, tab, bell. */
#include <assert.h>
#include <string.h>
#include "term.h"
static void blank(struct term *t, int row, int from) { for (int c = from; c < t->cols; c++) t->cells[row][c] = (struct term_cell){ ' ', 0 }; }
void term_init(struct term *t, int rows, int cols) {
  assert(rows > 0 && rows <= TERM_MAX_ROWS && cols > 0 && cols <= TERM_MAX_COLS); memset(t, 0, sizeof *t); t->rows = rows; t->cols = cols;
  for (int r = 0; r < rows; r++) blank(t, r, 0);
}
static void down(struct term *t) {
  if (t->row + 1 < t->rows) { t->row++; return; }
  memmove(t->cells[0], t->cells[1], (t->rows - 1) * sizeof t->cells[0]); blank(t, t->rows - 1, 0);
}
static void put(struct term *t, unsigned char c) {
  if (t->col == t->cols) { t->col = 0; down(t); }
  t->cells[t->row][t->col++] = (struct term_cell){ c, (unsigned char)t->reverse };
}
static int within(int v, int most) { return v < 1 ? 0 : v > most ? most - 1 : v - 1; }
static void sequence(struct term *t, unsigned char c) {
  int a = t->args[0], b = t->args[1];
  if (t->private_) {
    if (a == 1049 && c == 'h' && !t->alternate) { memcpy(t->saved, t->cells, sizeof t->cells); t->saved_row = t->row; t->saved_col = t->col; t->alternate = 1; for (int r = 0; r < t->rows; r++) blank(t, r, 0); }
    else if (a == 1049 && c == 'l' && t->alternate) { memcpy(t->cells, t->saved, sizeof t->cells); t->row = t->saved_row; t->col = t->saved_col; t->alternate = 0; }
    else if (a != 1049) t->unknown++;
    return;
  }
  if (c == 'H') { t->row = within(a, t->rows); t->col = within(b, t->cols); }
  else if (c == 'K' && !a) blank(t, t->row, t->col < t->cols ? t->col : t->cols - 1);
  else if (c == 'J' && !a) { blank(t, t->row, t->col < t->cols ? t->col : t->cols - 1); for (int r = t->row + 1; r < t->rows; r++) blank(t, r, 0); }
  else if (c == 'm' && (a == 0 || a == 7)) t->reverse = a == 7;
  else if (c == 'n' && a == 6) t->asked++;
  else if (c == 'C') { t->col += a ? a : 1; if (t->col >= t->cols) t->col = t->cols - 1; }      /* right, left: MicroPython's line editor */
  else if (c == 'D') { if (t->col == t->cols) t->col--; t->col -= a ? a : 1; if (t->col < 0) t->col = 0; }
  else t->unknown++;
}
void term_write(struct term *t, const void *bytes, size_t n) {
  for (const unsigned char *p = bytes; n; n--, p++) {
    unsigned char c = *p;
    if (t->state == 1) { if (c == '[') { t->state = 2; t->nargs = 0; t->private_ = 0; memset(t->args, 0, sizeof t->args); } else { t->unknown++; t->state = 0; } }
    else if (t->state == 2) {
      if (c == '?') t->private_ = 1;
      else if (c >= '0' && c <= '9') { if (t->args[t->nargs] < 100000) t->args[t->nargs] = 10 * t->args[t->nargs] + c - '0'; }
      else if (c == ';') { if (t->nargs < 3) t->nargs++; }
      else { t->state = 0; sequence(t, c); }
    }
    else if (c == 27) t->state = 1;
    else if (c == '\r') t->col = 0;
    else if (c == '\n') down(t);
    else if (c == '\b') { if (t->col == t->cols) t->col--; if (t->col) t->col--; }
    else if (c == '\t') { t->col = (t->col / 8 + 1) * 8; if (t->col >= t->cols) t->col = t->cols - 1; }
    else if (c == 7) t->bells++;
    else if (c >= 32 && c < 127) put(t, c);
    else t->unknown++;
  }
}
