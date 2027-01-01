// SPDX-License-Identifier: GPL-2.0-only
#include <assert.h>
#include "count.h"
long count_lines(FILE *f) { long n = 0; int c; while ((c = getc(f)) != EOF) n += c == '\n'; assert(!ferror(f)); return n; }
