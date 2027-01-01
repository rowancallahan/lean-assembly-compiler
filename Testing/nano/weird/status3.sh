#!/usr/bin/env bash
# Round three, the status register: status3.sh WORKDIR.  A runner whose output block has the size OUT (the shipped one
# chooses it from the work size).  Needs about 2 GB of memory.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../../.." && pwd); R=$G/Testing/nano/v2self; B2=$R/B2.bin; cd "$1"
sed -e 's/^#define OUT_CAP (work_len.*$/#define OUT_CAP (strtoull(getenv("OUT"), 0, 10))/' "$R/run/nanorun.c" > room.c
grep -q 'getenv("OUT")' room.c; cc -O2 -I "$R/run" room.c -o room; cc -O2 "$R/run/nanorun.c" -o nr
cat > rep.lean <<'P'
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => g n x (i + 1) (put o 65)
def m (x : List UInt8) : List UInt8 := g (len' x) x 0 []
P
./nr "$B2" rep.lean rep.bin 1024 2> /dev/null
head -c 1000 /dev/zero > small; head -c 1048576 /dev/zero > big; : > none
# $1 input, $2 output block, $3 MB of work, $4 the status that is expected
status() { local got; got=$( (OUT=$2 ./room rep.bin $1 out $3 2>&1 || true) | sed -n 's/.*a0 = \(-\?[0-9]*\).*/\1/p'); echo "input $1, output block $2, $3 MB: status $got"; test "$got" = "$4"; }
status small 1000 16 0      # the output fits exactly
status small 999 16 -3      # one byte less
status none 0 16 1          # nothing to say, no room needed
status big 10 1 -1          # too little memory AND too little room: memory wins
status big 10 512 -3        # with the memory, the second complaint
# the buffer capacity of 2^28 elements (status -2) lies behind the end of memory
cat > cap.lean <<'P'
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => g n x (i + 1) (put o 65)
def h : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => h n x (i + 1) (g (len' x) x 0 o)
def m (x : List UInt8) : List UInt8 := h 300 x 0 []
P
./nr "$B2" cap.lean cap.bin 1024 2> /dev/null
got=$( (./nr cap.bin big out 1900 2>&1 || true) | sed -n 's/.*a0 = \(-\?[0-9]*\).*/\1/p'); echo "300 MB of output asked for, 1900 MB of work: status $got"; test "$got" = -1
# a text that is refused: exit 4, a word, and no code
printf 'hello world' > junk.lean; r=0; ./nr "$B2" junk.lean junk.bin 1024 2> junk.err || r=$?; sed 's/, [0-9]* instr.*//' junk.err; test $r = 4; grep -q refused junk.err; test ! -s junk.bin
