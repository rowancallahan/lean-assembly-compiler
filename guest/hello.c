/* SPDX-License-Identifier: GPL-2.0-only
   HELLO WORDS: the words, and that variables and AVX work (with -mavx2 the loop is made of wide instructions). */
#include "guest.h"
static int calls = 41;                       /* .data: begins as 41 */
static float a[4096], b[4096];               /* .bss: begins as 0 */
static const char *greeting = "hello";       /* a pointer in .data */
int main(int argc, char **argv) {
  say(greeting); for (int i = 1; i < argc; i++) { say(" "); say(argv[i]); }
  must(b[4095] == 0); for (int i = 0; i < 4096; i++) a[i] = (float)i; for (int i = 0; i < 4096; i++) b[i] = a[i] * 2 + 1;
  float s = 0; for (int i = 0; i < 4096; i++) s += b[i] - a[i];
  say("\n"); say_number(++calls); say(" "); say_number((int64_t)s); say("\n"); return 0;
}
