// SPDX-License-Identifier: GPL-2.0-only
/* What busybox vi has beside the terminal (host.c): a built-in text, and the words for a save that is refused. */
#include "table.h"
static const char example[] = "This is the built-in example text of vi in the box.\nMove with h j k l, change with i x dd, leave with :q!\nThere is no right to save.\n";
static const struct table_file files[] = { { "example.txt", (const unsigned char *)example, sizeof example - 1 } };
void lb_terminal_setup(struct table_setup *s) { s->files = files; s->nfiles = 1; }
char *__real_strerror(int e);
char *__wrap_strerror(int e) { return e == 30 ? "no right to save" : __real_strerror(e); }      /* EROFS: what vi says when it may not save */
