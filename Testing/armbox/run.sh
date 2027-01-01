#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# ./run.sh [PROGRAM.S...] : build and run in QEMU (default: the ordinary test program). TEST, not proof.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
[ $# -gt 0 ] || set -- "$H/guest.S"
"$H/decide.sh" "$H/../restricted/Box/Program.lean" "$W/decide.a64" "$W"
"$H/build.sh" "$H" "$W/system.elf" "$W/decide.a64" "$@"
python3 -I -c 'import sys
open(sys.argv[1],"wb").write(b"".join((f"this is block {i:02d}\n".encode()*32)[:512] for i in range(16)))' "$W/disk"
status=0; "$H/qemu.sh" "$W/system.elf" "$W/disk" || status=$?
echo; echo "exit status $status"; exit $status
