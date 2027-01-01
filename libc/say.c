/* SPDX-License-Identifier: GPL-2.0-only
   From guest/guest.c: the helpers that table.c uses */
#include "guest.h"
__attribute__((visibility("hidden"))) void print(const void *p, size_t n) {
  const char *c = p; while (n) { size_t k = n < 4096 ? n : 4096; if (print_part(c, k) != YES) finish(1); c += k; n -= k; }
}
void say(const char *text) { print(text, strlen(text)); }
void say_number(int64_t n) {
  char b[20]; int i = 20; uint64_t u = n < 0 ? -(uint64_t)n : (uint64_t)n;
  do b[--i] = '0' + u % 10; while (u /= 10);
  if (n < 0) say("-");
  print(b + i, 20 - i);
}
