#!/bin/sh
# Are the words in Restricted/BoxCode.lean the bytes the assembler makes from box.S?
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d)
riscv64-linux-gnu-gcc -march=rv64i_zicsr -mabi=lp64 -c box.S -o "$t/box.o"
riscv64-linux-gnu-ld -Ttext=0x80000000 -e down "$t/box.o" -o "$t/box.elf"
riscv64-linux-gnu-objcopy -O binary -j .text "$t/box.elf" "$t/box.bin"
od -An -v -tx4 -w4 "$t/box.bin" | tr -d ' ' > "$t/asm"
sed -n 's/^  0x\([0-9a-f]\{8\}\)#32.*/\1/p' Restricted/BoxCode.lean > "$t/lean"
test -s "$t/lean"
diff "$t/asm" "$t/lean"
echo "boxbytes: $(wc -l < "$t/asm") words, the same"
rm -r "$t"
