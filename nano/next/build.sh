#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUTDIR NANO TOOLS: the screen with the shell, not finished: the programs here and those of nano/, compiled by a nano whose lists grow (NANO, c472249e), and the tools (TOOLS, 14cec1c0) into x86-64 code; and OUTDIR/w/image, OUTDIR/host as test/host.sh makes them.
# An output of a program can have an eighth of its work memory now: so the base gets other places, see the `sed` below, and nothing has to be proved about the length of an output. UNPROVEN GLUE.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) N=$(cd "$2" && pwd) C=$(cd "$3" && pwd)/Testing/programs/cli O=$(mkdir -p "$1/w" && cd "$1" && pwd); export V=$N/Testing/nano/v2self
[ "$(git -C "$N" rev-parse HEAD)" = c472249e71c72243ee1af1a5da3f3c6185367a66 ]; git -C "$N" diff --quiet HEAD; [ "$(git -C "$3" rev-parse HEAD)" = 14cec1c0557f4912eea88658299a3c36c83ae11a ] && git -C "$3" diff --quiet HEAD
[ -x "$O/w/nanorun" ] || cc -O2 "$V/run/nanorun.c" -o "$O/w/nanorun"
[ -s "$O/w/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/w/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/w/jx86.bin" 1024 2> "$O/w/jx86.log"; }
one() { set -euo pipefail; f=$1; t=$(basename "$f" .lean); s=$O/w/$t.lean
  { for l in $(sed -n 's/^-- lib: //p' "$f"); do cat "$H/lib/$l.lean" 2> /dev/null || cat "$C/lib/$l.lean"; done; [ $t != dir ] || sed "/^def m /,\$d" "$N/Testing/programs/drivers/nano/fat.lean"; cat "$f"; } > "$s.new"
  [ -s "$O/w/$t.x86" ] && cmp -s "$s.new" "$s" && { rm "$s.new"; exit 0; }
  mv "$s.new" "$s"; rm -f "$O/w/$t.rv" "$O/w/$t.x86"
  "$O/w/nanorun" "$V/B2.bin" "$s" "$O/w/$t.rv" 1024 2> "$O/w/$t.log" || true; [ -s "$O/w/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$O/w/$t.log")"; exit 1; }
  "$O/w/nanorun" "$O/w/jx86.bin" "$O/w/$t.rv" "$O/w/$t.x86" 1024 2> "$O/w/$t.xlog"; [ -s "$O/w/$t.x86" ]; echo "$t: $(stat -c %s "$O/w/$t.x86") bytes of code"; }
export -f one
{ for f in "$H"/../*.lean; do [ -f "$H/$(basename "$f")" ] && echo "$H/$(basename "$f")" || echo "$f"; done; ls "$H"/{shell,call}.lean; for t in $(sed -n 's/^TOOLS="\(.*\)"/\1/p' "$H/../../spec/tools.sh") comm diff join paste patch printf sed tr tsort; do echo "$C/tools/$t.lean"; done; echo "$N/Testing/programs/drivers/nano/fat.lean"; } | xargs -P 4 -I{} bash -c 'one {}'
python3 - "$H/../.." "$O" <<'P'
import sys
H, O = sys.argv[1:]; b = open(H + "/start/base.lean").read(); f = open(H + "/test/firm.c").read()
def ed(t, l):
    for x, y in l: assert t.count(x) == 1, (t.count(x), x); t = t.replace(x, y)
    return t
i = b.index('"uuencode"') + 10
b = b[:i] + "".join(f', "{n}"' for n in "comm diff join paste patch printf sed tr tsort parse glob shell call".split()) + b[i:]
b = ed(b, [("def SIZE : Nat := 0x2000000", "def SIZE : Nat := 0x5000000"), ("def REC : Nat := 0x83000000", "def REC : Nat := 0x86000000"), ("def BUF : Nat := 0x83200000", "def BUF : Nat := 0x89000000"), ("def V : Nat := 0x83300000", "def V : Nat := 0x89100000"), ("def WORK : Nat := 0x88000000", "def WORK : Nat := 0x8A000000"),
           (".num 8 (W + 0x200000)", ".num 8 (W + 0x2000000)"),
           # before each read the firmware is asked again what the device can do. If the disk was taken out, or it is another one, that read fails: the pointers of the start may lie in memory that the firmware has given back
           (".st 11 176 2, .mov 9 2, .mov 0 8, .shl 0 5, .num 3 DEV, .add 3 0, .mov 8 1, .ld 1 3 0, .ld 2 3 8], real 10 BUF,",
            ".st 11 176 2, .st 11 224 8, .st 11 232 1, .shl 8 3, .num 3 HANDLES, .add 3 8, .ld 1 3 0], real 2 BLOCKS, real 8 (V + 160), [.ld 0 11 (0x1000 + 152)], gate 216, [.cmpi 0 0, .jcc equal 218, .lab 217, .num 3 (W + 0x1200010), .ld 0 3 0, .num 1 4294967297, .add 0 1, .st 3 0 0, .jmp loop, .lab 218],\n"
            "  [.ld 0 11 224, .shl 0 5, .num 3 DEV, .add 3 0, .ld 0 11 160, .ld 1 3 0, .cmp 0 1, .jcc unequal 217, .ld 9 11 176, .ld 8 11 232, .ld 2 3 8], real 10 BUF,"),
           ("[.cmpi 0 0, .jcc equal 208, .num 3 (W + 0x1200010)", "[.cmpi 0 0, .jcc equal 208, .num 3 (W + 0x1200010)")]); open(O + "/base.lean", "w").write(b)
f = ed(f, [("OUT = 2 << 20", "OUT = 32 << 20"), ("0xA5, 64 << 20", "0xA5, 160 << 20")]); open(O + "/firm.c", "w").write(f); open(O + "/dot", "w").write("\1\1" + "".join(map(chr, range(32, 127))))
P
gcc -O2 -mno-red-zone -mgeneral-regs-only "$O/firm.c" -o "$O/host"
lean --run "$O/base.lean" "$O/w" "$O/dot" > "$O/image.new"; mv "$O/image.new" "$O/w/image"
# EFI=1: also OUTDIR/small.efi, as start/build.sh makes it
[ -z "${EFI:-}" ] || { s=small; mkdir -p "$O/gen/$s"; python3 - "$N/Testing/programs/drivers/fonts/$s.pgm" "$O/$s.font" <<'P'
import sys
magic, wh, top, b = open(sys.argv[1], "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); assert (magic, top, w % 95, len(b)) == (b"P5", b"255", 0, w * h); c = w // 95
open(sys.argv[2], "wb").write(bytes([c, h]) + b"".join(b[y * w + i * c:y * w + i * c + c] for i in range(95) for y in range(h)))
P
lean --run "$O/base.lean" "$O/w" "$O/$s.font" "$O/gen/$s/prep" > "$O/gen/$s/image"
x86_64-w64-mingw32-gcc -nostdlib -shared -Wl,--subsystem,10 -Wl,--no-insert-timestamp -Wl,--disable-auto-image-base -Wl,--disable-nxcompat -Wl,-e,efi_main -Wa,-I,"$O/gen/$s" "$H/../../start/entry.S" -o "$O/$s.efi"; echo "$O/$s.efi: $(stat -c %s "$O/$s.efi") bytes"; }
