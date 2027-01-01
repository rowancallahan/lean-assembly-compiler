/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   A terminal in the library: the bytes that busybox vi and less write, into a grid of letters. Untrusted code in the box. It knows exactly what those two write; anything else is counted and shows in `unknown`. */
#ifndef TERM_H
#define TERM_H
#include <stddef.h>
#define TERM_MAX_ROWS 100
#define TERM_MAX_COLS 240
struct term_cell { unsigned char letter, reverse; };
struct term {
  int rows, cols, row, col;      /* col == cols: the last column is written, the next letter goes to the next line */
  int reverse, alternate, unknown, bells, asked /* ESC [ 6 n: whoever types the keys owes ESC [ row;col R */, state, nargs, args[4], private_;
  struct term_cell cells[TERM_MAX_ROWS][TERM_MAX_COLS], saved[TERM_MAX_ROWS][TERM_MAX_COLS]; int saved_row, saved_col;
};
void term_init(struct term *t, int rows, int cols);
void term_write(struct term *t, const void *bytes, size_t n);
#endif
