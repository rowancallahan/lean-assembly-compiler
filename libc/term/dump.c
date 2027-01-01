/* SPDX-License-Identifier: GPL-2.0-only
   dump ROWS COLS < BYTES: the grid of term.c: a line of letters and a line of marks (1: reverse) for each row, then the cursor and what was not understood. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "term.h"
int main(int c, char **v) {
  static struct term t; static char in[1 << 22]; assert(c == 3); term_init(&t, atoi(v[1]), atoi(v[2]));
  size_t n = fread(in, 1, sizeof in, stdin); assert(n < sizeof in); for (size_t i = 0; i < n; i += 7) term_write(&t, in + i, n - i < 7 ? n - i : 7);      /* in pieces, as a program writes */
  for (int r = 0; r < t.rows; r++) { for (int k = 0; k < t.cols; k++) putchar(t.cells[r][k].letter); putchar('\n'); for (int k = 0; k < t.cols; k++) putchar('0' + t.cells[r][k].reverse); putchar('\n'); }
  printf("%d %d %d %d\n", t.col, t.row, t.unknown, t.asked); return 0;
}
