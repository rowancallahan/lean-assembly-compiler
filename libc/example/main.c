// SPDX-License-Identifier: GPL-2.0-only
#include <stdio.h>
#include "count.h"
int main(int argc, char **argv) {
  if (argc != 2) { fputs("use: count FILE\n", stderr); return 2; }
  FILE *f = fopen(argv[1], "r"); if (!f) { perror(argv[1]); return 1; }
  printf("%s: %ld lines\n", argv[1], count_lines(f)); return 0;
}
