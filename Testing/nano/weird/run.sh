#!/usr/bin/env bash
# Weird but true: programs whose answer surprises (nano against Lean, against expected.txt), what happens past an output block and what stays in memory, and broken compilers the specification allows (Broken.lean, needs a built Spec). 50 seconds. See WEIRD.md.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../../.." && pwd); T=$(mktemp -d); R=$G/Testing/nano/v2self; cp "$G/lean-toolchain" "$T/"
cc -O2 "$R/run/nanorun.c" -o "$T/nr"
python3 "$H/weird.py" "$H/programs.txt" "$T" > "$T/got.txt"; diff "$H/expected.txt" "$T/got.txt"; echo "programs: $(wc -l < "$T/got.txt") as expected, $(grep -c 'DIFFERENT\|LEAN REFUSES' "$T/got.txt" || true) where nano and Lean differ"
# round two: more odd texts (where they differ: WEIRD.md, round two), then all of them on x86-64 as well
mkdir "$T/two"; cp "$T/nr" "$T/two/"
python3 "$H/weird.py" "$H/programs2.txt" "$T/two" > "$T/got2.txt"; diff "$H/expected2.txt" "$T/got2.txt"; echo "programs, round two: $(wc -l < "$T/got2.txt") as expected, $(grep -c 'DIFFERENT\|LEAN REFUSES' "$T/got2.txt" || true) where nano and Lean differ"
if [ "$(uname -m)" = x86_64 ]; then python3 "$H/both.py" "$T/two"; else echo "two machines: not checked (needs an x86-64 host)"; fi
# round three: refused texts, a comment that hides a line, and the status register
mkdir "$T/three"; cp "$T/nr" "$T/three/"
python3 "$H/weird.py" "$H/programs3.txt" "$T/three" > "$T/got3.txt"; diff "$H/expected3.txt" "$T/got3.txt"; echo "programs, round three: $(wc -l < "$T/got3.txt") as expected"
bash "$H/status3.sh" "$T/three"
# without the runner's own check of the input length, and with a picture of the memory
sed -e 's/^.*in_len <= (1ull << 20).*$//' -e '/^static/!s/write_output(argv/{FILE*q=fopen("work","wb");fwrite(mem,1,1<<24,q);fclose(q);} write_output(argv/' "$R/run/nanorun.c" > "$T/open.c"; cc -O2 -I "$R/run" "$T/open.c" -o "$T/open"; cd "$T"
for p in cat leak; do ./nr "$R/B2.bin" "$H/$p.lean" $p.bin 1024 2> /dev/null; done
head -c 2097153 /dev/zero | tr '\0' a > long; ./open cat.bin long out 256 2>&1 | grep "a0 = 0 (ok), a1 = 2097153"; echo "   ^ one byte more than the output block (2,097,152): written past its end, and reported as ok"
echo -n geheim42 > s; ./open leak.bin s out 16 2> /dev/null; python3 -c 'assert b"".join(bytes([c]) + bytes(7) for c in b"geheim42") in open("work", "rb").read(); print("what was read stays in the work block after the end")'
cd "$G"; if [ -f .lake/build/lib/lean/Spec/Loader.olean ]; then LEAN_PATH=$G/.lake/build/lib/lean lean "$H/Broken.lean" > "$T/broken.txt"; if grep -q sorry "$T/broken.txt"; then exit 1; fi; grep axioms "$T/broken.txt"; else echo "Broken.lean: not checked (lake build Spec first)"; fi
