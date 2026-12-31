#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUT NANO: nano compiles login/seal.lean into OUT/login/seal.x86; OUT/login/host runs it on this computer. NANO: nano at its fixed commit. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); N=$(cd "$2" && pwd); O=$(mkdir -p "$1/login" && cd "$1/login" && pwd); V=$N/Testing/nano/v2self
[ "$(git -C "$N" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$N" diff --quiet HEAD || { echo "nano is not at its fixed commit" >&2; exit 1; }
[ -x "$O/nanorun" ] || cc -O2 "$V/run/nanorun.c" -o "$O/nanorun"
[ -s "$O/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/jx86.bin" 1024 2> "$O/jx86.log"; }
cp "$H/seal.lean" "$O/seal.lean"; : > "$O/seal.rv"; : > "$O/seal.x86"
"$O/nanorun" "$V/B2.bin" "$O/seal.lean" "$O/seal.rv" 1024 2> "$O/seal.log" || true; [ -s "$O/seal.rv" ] || { echo "nano refuses seal: $(tail -1 "$O/seal.log")"; exit 1; }
"$O/nanorun" "$O/jx86.bin" "$O/seal.rv" "$O/seal.x86" 1024 2> "$O/seal.xlog"; [ -s "$O/seal.x86" ]; echo "seal: $(stat -c %s "$O/seal.x86") bytes of code"
cc -O2 -Wall "$H/host.c" -o "$O/host"
