#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# test.sh: each program on real Linux and with table.c behind the adapter must give the same output, messages and status.
# Needs x86-64 Linux with seccomp, gcc, musl-gcc, busybox-static, mtools, dosfstools.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -r "$T"' EXIT; cd "$T"
T_FLAGS="-ffreestanding -fno-builtin -fno-stack-protector -mgeneral-regs-only -fno-tree-loop-distribute-patterns"
gcc -O2 -Wall -Wextra $T_FLAGS -c "$H/table.c" -o table.o
[ -z "$(nm -u table.o | grep -v ' host_')" ]        # no C library
gcc -O2 -Wall -Wextra -Wno-unused-parameter -fno-stack-protector -fno-builtin -I"$H" -o adapter "$H/adapter.c" table.o
gcc -O2 -Wall -Wextra -ffreestanding -fno-stack-protector -I"$H" -I"$H/../../../guest" -c "$H/host_box.c" -o host_box.o
cp "$(command -v busybox)" bb
cat > cat.c <<'C'
#include <assert.h>
#include <stdio.h>
int main(int c, char **v) { assert(c == 2); FILE *f = fopen(v[1], "r"); if (!f) { perror(v[1]); return 1; } char b[256]; size_t n; while ((n = fread(b, 1, sizeof b, f))) assert(fwrite(b, 1, n, stdout) == n); assert(!ferror(f)); return 0; }
C
musl-gcc -static -O2 -o mcat cat.c; gcc -static -O2 -o gcat cat.c
printf 'pear 3\napple 1\nplum 2\n' > in; seq 20000 | sed 's/^/line /' > big; : > empty
# a FAT32 volume that begins at block 64 of the image
truncate -s 40M vol; mkfs.fat -F 32 -s 1 vol >/dev/null; mmd -i vol ::/sub; mcopy -i vol in big empty ::/; mcopy -i vol big ::/sub/b.txt
V=$((40 * 2048)); { head -c $((64 * 512)) /dev/zero; cat vol; } > img; mkdir sub; cp big sub/b.txt
n=0
same() { # where (mem or disk), program, arguments
  local w=$1 a=0 b=0; shift; local o=(-f in -f big -f empty); [ "$w" = disk ] && o=(-d img 64 $V)
  "./$1" "${@:2}" >want 2>werr </dev/null || a=$?; ./adapter "${o[@]}" "$1" "${@:2}" >got 2>gerr </dev/null || b=$?
  cmp want got && cmp werr gerr && [ $a = $b ] || { echo "DIFFERS ($w): $* (status $a, $b)"; cat gerr; exit 1; }
  n=$((n + 1)); }
for w in mem disk; do
  same $w bb echo hello world; same $w bb echo -n x; same $w bb echo -e 'a\tb'
  for f in in big empty; do same $w mcat $f; same $w gcat $f; for p in cat wc "wc -l" "wc -c" sort "grep pl" "grep -c 1"; do same $w bb $p $f; done; done
  same $w bb cat in big; same $w bb wc in big; same $w mcat nothing; same $w gcat nothing; same $w bb cat nothing; same $w bb grep zebra in
done
same disk bb cat sub/b.txt; same disk bb wc sub/b.txt; same disk bb cat SUB/../in
echo "$n runs equal to Linux"
# planted
cat > odd.c <<'C'
#include <unistd.h>
#include <errno.h>
int main(void) { return syscall(110) == -1 && errno == ENOSYS ? 7 : 1; }   /* getppid: not in the table */
C
cat > out.c <<'C'
#include <fcntl.h>
#include <errno.h>
int main(void) { return open("/etc/passwd", O_RDONLY) == -1 && errno == ENOENT && open("in", O_WRONLY) == -1 && errno == EROFS ? 7 : 1; }
C
cat > no.c <<'C'
#include <fcntl.h>
#include <errno.h>
int main(void) { return open("in", O_RDONLY) == -1 && errno == EACCES ? 7 : 1; }
C
for p in odd out no; do musl-gcc -static -O2 -o $p $p.c; done
s=0; ./adapter odd 2>gerr || s=$?; [ $s = 7 ]; [ "$(cat gerr)" = "table: unknown call 110" ]
s=0; ./adapter -f in out || s=$?; [ $s = 7 ]
s=0; cp img before; ./adapter no || s=$?; [ $s = 7 ]                                          # no disk: no right
s=0; ./adapter -d img 64 0 no || s=$?; [ $s = 7 ]
# a right to a part of the volume only: -EACCES through the library, and nothing changes
cat > part.c <<'C'
#include <fcntl.h>
#include <errno.h>
#include <unistd.h>
int main(void) { char c; int f = open("in", O_RDONLY); return f < 0 ? errno : read(f, &c, 1) == 1 ? 0 : errno; }
C
musl-gcc -static -O2 -o part part.c; s=0; ./adapter -d img 64 32 part 2>gerr || s=$?
[ $s = 13 ]; cmp img before
echo "planted: unknown call, file not there, writing, no right: as they must be"
# as in the sandbox, where cpuid and rdtsc are faults
for p in mcat gcat "bb echo"; do s=0; ( ./adapter -x -f in $p in >/dev/null 2>&1 ) 2>/dev/null || s=$?; echo "with cpuid and rdtsc as faults: $p: status $s"; done
