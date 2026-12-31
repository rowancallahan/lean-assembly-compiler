/* SPDX-License-Identifier: GPL-2.0-only
   r:3 w:3 BLOCK TEXT: shows the text in the first block that it may write, writes TEXT there, and reads it again. */
#include "guest.h"
static char old[512], new[512], again[512];
int main(int argc, char **argv) {
  must(argc == 2); must(RIGHTS->reads >= 1 && RIGHTS->writes >= 1); uint64_t b = RIGHTS->write[0].first; size_t n = strlen(argv[1]); must(n < 512);
  must(read_block(b, old) == YES); size_t k = 0; while (k < 512 && old[k] >= ' ' && old[k] < 127) k++;
  say("block "); say_number((int64_t)b); say(" was: "); print(old, k); say("\n");
  memcpy(new, argv[1], n); must(write_block(b, new) == YES); must(flush() == YES); must(read_block(b, again) == YES); must(!memcmp(new, again, 512));
  say("now: "); say(again); say("\n"); return 0;
}
