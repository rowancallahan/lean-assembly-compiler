#!/usr/bin/env bash
# Weird but true: programs whose answer surprises (nano against Lean, against expected.txt), what happens past an output block and what stays in memory, and broken compilers the specification allows (Broken.lean, needs a built Spec). 20 seconds. See WEIRD.md.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../../.." && pwd); T=$(mktemp -d); R=$G/Testing/nano/v2self; cp "$G/lean-toolchain" "$T/"
cc -O2 "$R/run/nanorun.c" -o "$T/nr"
python3 "$H/weird.py" "$H/programs.txt" "$T" > "$T/got.txt"; diff "$H/expected.txt" "$T/got.txt"; echo "programs: $(wc -l < "$T/got.txt") as expected, $(grep -c 'DIFFERENT\|LEAN REFUSES' "$T/got.txt" || true) where nano and Lean differ"
# without the runner's own check of the input length, and with a picture of the memory
sed -e 's/^.*in_len <= (1ull << 20).*$//' -e '/^static/!s/write_output(argv/{FILE*q=fopen("work","wb");fwrite(mem,1,1<<24,q);fclose(q);} write_output(argv/' "$R/run/nanorun.c" > "$T/open.c"; cc -O2 -I "$R/run" "$T/open.c" -o "$T/open"; cd "$T"
for p in cat leak; do ./nr "$R/B2.bin" "$H/$p.lean" $p.bin 1024 2> /dev/null; done
head -c 2097153 /dev/zero | tr '\0' a > long; ./open cat.bin long out 256 2>&1 | grep "a0 = 0 (ok), a1 = 2097153"; echo "   ^ one byte more than the output block (2,097,152): written past its end, and reported as ok"
echo -n geheim42 > s; ./open leak.bin s out 16 2> /dev/null; python3 -c 'assert b"".join(bytes([c]) + bytes(7) for c in b"geheim42") in open("work", "rb").read(); print("what was read stays in the work block after the end")'
cd "$G"; if [ -f .lake/build/lib/lean/Spec/Loader.olean ]; then lake env lean "$H/Broken.lean" | grep axioms; else echo "Broken.lean: not checked (lake build Spec first)"; fi
