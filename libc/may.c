/* SPDX-License-Identifier: GPL-2.0-only
   may NAME..: which of them access() says may be read */
#include <stdio.h>
#include <unistd.h>
int main(int c, char **v) { for (int i = 1; i < c; i++) printf("%s %s\n", v[i], access(v[i], R_OK) ? "-" : "r"); return 0; }
