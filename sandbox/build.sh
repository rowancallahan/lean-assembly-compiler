#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO: OUTDIR/sandbox.efi, what the firmware starts: start/entry.S, the base and the programs sys, show, words; fat, boxtables and boxgates from nano's commit. Needs lean, gcc and x86_64-w64-mingw32-gcc, the last two only as assembler and linker. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); export N=$(cd "$2" && pwd) O=$(mkdir -p "$1/s" && cd "$1/s" && pwd); export V=$N/Testing/nano/v2self
# Another nano needs a new look first: with this one an output has at most 2 MiB (NanoMain.out_le), more than that ends with status -2 before anything is written behind its place. `sys` needs no such limit (m_short); show, words, fat, boxtables and boxgates have 16 MiB, and the cells of `sys` lie behind them: a nano whose lists grow with the 208 MiB of work memory could give 26
[ "$(git -C "$N" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$N" diff --quiet HEAD || { echo "nano is not at the commit that this was looked at with; see the lines above in build.sh" >&2; exit 1; }
c=$(git -C "$N" rev-parse HEAD); [ "$(cat "$O/nano" 2> /dev/null)" = "$c" ] || { rm -f "$O"/*.{rv,x86} "$O/jx86.bin" "$O/nanorun"; echo "$c" > "$O/nano"; }      # another compiler: everything anew
[ -x "$O/nanorun" ] || cc -O2 "$V/run/nanorun.c" -o "$O/nanorun"
[ -s "$O/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/jx86.bin" 1024 2> "$O/jx86.log"; }
one() { set -euo pipefail; t=$(basename "$1" .lean); s=$O/$t.lean
  [ -s "$O/$t.x86" ] && cmp -s "$1" "$s" && exit 0
  cp "$1" "$s"; : > "$O/$t.rv"; : > "$O/$t.x86"      # empty until it is made
  "$O/nanorun" "$V/B2.bin" "$s" "$O/$t.rv" 1024 2> "$O/$t.log" || true; [ -s "$O/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$O/$t.log")"; exit 1; }
  "$O/nanorun" "$O/jx86.bin" "$O/$t.rv" "$O/$t.x86" 1024 2> "$O/$t.xlog"; [ -s "$O/$t.x86" ]; echo "$t: $(stat -c %s "$O/$t.x86") bytes of code"; }
export -f one
printf '%s\n' "$H"/{sys,show,words}.lean "$N"/Testing/programs/drivers/nano/{fat,boxtables,boxgates}.lean "$H/../look/paint.lean" | xargs -P 4 -I{} bash -c 'one {}'
gcc -c "$H/ring.S" -o "$O/ring.o"; ld -Ttext 0 -e 0 --oformat binary "$O/ring.o" -o "$O/ring.bin"
{ sed '/^\/-! ## Where things lie/,$d' "$H/../start/base.lean"; sed '/^-- PREP$/,$d' "$H/base.lean"; sed -n '/^namespace Prep$/,/^end Prep$/p' "$H/../start/base.lean"; sed -n '/^-- PREP$/,$p' "$H/base.lean"; } > "$O/base.lean"
# the letters of look/fonts, one after the other as paint wants them: for each font the three sizes, for each size the 95 letters
python3 -I - "$H/../look/fonts" > "$O/fonts.bin" <<'P'
import sys
for f in "jetbrains", "slab", "hack":
    for s, w, h in ("normal", 10, 22), ("large", 14, 32), ("huge", 20, 44):
        magic, wh, top, b = open(f"{sys.argv[1]}/{f}-{s}.pgm", "rb").read().split(b"\n", 3); assert (magic, wh, top, len(b)) == (b"P5", b"%d %d" % (95 * w, h), b"255", 95 * w * h)
        sys.stdout.buffer.write(b"".join(b[y * 95 * w + i * w:y * 95 * w + i * w + w] for i in range(95) for y in range(h)))
P
lean --run "$O/base.lean" "$O" "$O/ring.bin" "$O/prep" "$O/fonts.bin" > "$O/image"
x86_64-w64-mingw32-gcc -nostdlib -shared -Wl,--subsystem,10 -Wl,--no-insert-timestamp -Wl,--disable-auto-image-base -Wl,--disable-nxcompat -Wl,-e,efi_main -Wa,-I,"$O" "$H/../start/entry.S" -o "$O/../sandbox.efi"
python3 -c 'import sys; e, i = (open(f, "rb").read() for f in sys.argv[1:]); assert e.count(i) == 1; z = bytes.fromhex("4989842000000000" "4d8d842008000000"); assert i.count(z) == 1; a = i.find(z); assert (a - 9) // 4096 == (a + 21) // 4096, "the loop that writes zeros lies in two pages: ten times slower in QEMU"' "$O/../sandbox.efi" "$O/image"; echo "sandbox.efi: $(stat -c %s "$O/../sandbox.efi") bytes"
