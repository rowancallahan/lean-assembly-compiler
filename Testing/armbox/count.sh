#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# count.sh : instructions in the system (data and padding nops in the code sections are not counted).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
"$H/decide.sh" "$H/../restricted/Box/Program.lean" "$W/decide.a64" "$W"
for f in adapter kernel drivers; do
  aarch64-linux-gnu-gcc -c -I"$H" -DDECIDE="\"$W/decide.a64\"" "$H/$f.S" -o "$W/$f.o"
  aarch64-linux-gnu-objdump -d "$W/$f.o" > "$W/$f.txt"
  # decide's words are included into kernel.o; they are counted on their own line
  awk -v f=$f '/^[0-9a-f]+ <.*>:$/ { skip = ($2 == "<decide>:") } !skip && /^ +[0-9a-f]+:\t[0-9a-f]{8} \t/ && $3 !~ /^\./ && $0 !~ /\tnop/ { n++ } END { printf "%-10s %5d\n", f, n }' "$W/$f.txt"
done
printf '%-10s %5d\n' decide $(( $(stat -c %s "$W/decide.a64") / 4 ))
