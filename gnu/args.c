/* SPDX-License-Identifier: GPL-2.0-only
   For the tests only, in front of busybox's main: `busybox @FILE` takes its words from FILE, each ended by a 0. The prompt of the sandbox has no quotes. */
#include <assert.h>
#include <stdio.h>
int bb_main(int, char **);
int main(int argc, char **argv) {
  if (argc != 2 || argv[1][0] != '@') return bb_main(argc, argv);
  static char text[65536], *word[512]; FILE *f = fopen(argv[1] + 1, "r"); assert(f);
  size_t n = fread(text, 1, sizeof text, f); assert(!ferror(f) && n && n < sizeof text && !text[n - 1]); fclose(f);
  int k = 0; word[k++] = "busybox";
  for (size_t i = 0; i < n; i++) if (!i || !text[i - 1]) { assert(k < 511); word[k++] = text + i; }
  return bb_main(k, word);
}
