/* SPDX-License-Identifier: GPL-2.0-only
   may NAME..: which of them access() says may be read */
#include <assert.h>
#include <stdio.h>
#include <termios.h>
#include <unistd.h>
int main(int c, char **v) {
  struct termios t, u; if (!tcgetattr(1, &t)) { assert(t.c_lflag & ICANON); cfmakeraw(&t); assert(!tcsetattr(1, TCSANOW, &t) && !tcgetattr(1, &u) && !(u.c_lflag & ICANON)); puts("raw"); }
  for (int i = 1; i < c; i++) printf("%s %s\n", v[i], access(v[i], R_OK) ? "-" : "r"); return 0; }
