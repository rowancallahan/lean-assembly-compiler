#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# test.sh: each program on real Linux and in the adapter must give the same output, messages and status. Needs musl-gcc, gcc, busybox-static, x86-64 Linux with seccomp.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -r "$T"' EXIT; cd "$T"
gcc -O2 -Wall -Wextra -Wno-unused-parameter -Wno-misleading-indentation -fno-stack-protector -fno-builtin -o adapter "$H/adapter.c"
cp "$(command -v busybox)" bb
cat > cat.c <<'C'
#include <assert.h>
#include <stdio.h>
int main(int c, char **v) { assert(c == 2); FILE *f = fopen(v[1], "r"); if (!f) { perror(v[1]); return 1; } char b[256]; size_t n; while ((n = fread(b, 1, sizeof b, f))) assert(fwrite(b, 1, n, stdout) == n); assert(!ferror(f)); return 0; }
C
musl-gcc -static -O2 -o mcat cat.c; gcc -static -O2 -o gcat cat.c
printf 'pear 3\napple 1\nplum 2\n' > in; seq 20000 | sed 's/^/line /' > big
n=0
same() { # words..: the program and its arguments
  local a=0 b=0; "./$1" "${@:2}" >want 2>werr </dev/null || a=$?; ./adapter -f in -f big "$1" "${@:2}" >got 2>gerr </dev/null || b=$?
  cmp want got && cmp werr gerr && [ $a = $b ] || { echo "DIFFERS: $* (status $a, $b)"; cat gerr; exit 1; }
  n=$((n + 1)); }
for f in in big; do same mcat $f; same gcat $f; for w in cat sort "sort -r" "grep pl" "grep -c 1" wc "wc -l"; do same bb $w $f; done; done
same mcat nothing; same gcat nothing; same bb cat nothing; same bb grep zebra in      # status 1
echo "$n runs equal to Linux"
# planted: a call that is not in the table stops the run and is named; a file that was not given is not there
cat > odd.c <<'C'
#include <unistd.h>
int main(void) { write(1, "before\n", 7); getppid(); write(1, "after\n", 6); return 0; }
C
cat > out.c <<'C'
#include <fcntl.h>
#include <errno.h>
int main(void) { return open("/etc/passwd", O_RDONLY) == -1 && errno == ENOENT && open("in", O_WRONLY) == -1 && errno == EROFS ? 7 : 1; }
C
musl-gcc -static -O2 -o odd odd.c; musl-gcc -static -O2 -o out out.c
s=0; ./adapter odd >got 2>gerr || s=$?; [ $s = 125 ] && [ "$(cat got)" = before ] && [ "$(cat gerr)" = "adapter: unknown call 110" ]
s=0; ./adapter -f in out || s=$?; [ $s = 7 ]
echo "planted: unknown call seen (110), file outside the table refused"
# as in LeanBox, where cpuid and rdtsc are faults
for p in mcat gcat "bb sort"; do s=0; ( ./adapter -x -f in $p in >/dev/null 2>&1 ) 2>/dev/null || s=$?; echo "with cpuid and rdtsc as faults: $p: status $s"; done
