#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh PROGRAM FILE.c|FILE.rs [FILE.. OPTIONS..]: makes PROGRAM, a raw file for the sandbox, with $CC (gcc if not said; clang works too). A .rs file goes through rustc. OPTIONS go to the C compiler, -mavx2 for example. See README.md
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) P=$(realpath -m "$1") CC=${CC:-gcc}; shift; T=$(mktemp -d); trap 'rm -r "$T"' EXIT
F=(-O2 -std=gnu11 -Wall -Wextra -ffreestanding -fpie -fvisibility=hidden -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none -fno-tree-loop-distribute-patterns -I"$H")
V=$("$CC" --version); if [[ $V == *clang* ]]; then F=("${F[@]/-fno-tree-loop-distribute-patterns/-fno-builtin}"); else F+=(-mstringop-strategy=unrolled_loop); fi      # the first: memset must not become a call of memset; the second: no `rep`, see README.md
C=() O=() n=0; for a; do case $a in
  *.c) C+=("$a");;
  *.rs) n=$((n + 1)); rustc --edition 2021 -O -C panic=abort -C relocation-model=pie --emit=obj --crate-type=lib -o "$T/r$n.o" "$a"; O+=("$T/r$n.o" "$(rustc --print sysroot)"/lib/rustlib/x86_64-unknown-linux-gnu/lib/libcore-*.rlib);;
  *) F+=("$a");; esac; done
n=0; for c in "$H/guest.c" "${C[@]}"; do n=$((n + 1)); "$CC" "${F[@]}" -c "$c" -o "$T/c$n.o"; O+=("$T/c$n.o"); done
ld -static -no-pie -nostdlib --gc-sections -z noexecstack -T "$H/guest.ld" "${O[@]}" -o "$T/elf"
objcopy -O binary "$T/elf" "$P"; [ "$(stat -c %s "$P")" -gt 0 ]
objdump -d "$T/elf" > "$T/text"; ! grep -qw rep "$T/text" || echo "note: $(basename "$P") has instructions with \`rep\`: they run, but one theorem does not speak of them, see README.md"
echo "$(basename "$P"): $(stat -c %s "$P") bytes"
