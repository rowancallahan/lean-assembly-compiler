#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# host.sh OUTDIR: after nano/build.sh or start/build.sh, makes OUTDIR/host, the base as a Linux program (firm.c), and OUTDIR/w/image, the base and the programs with a font of one pixel, which it runs. UNPROVEN test glue.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); O=$(cd "$1" && pwd)
gcc -O2 -mno-red-zone -mgeneral-regs-only "$H/firm.c" -o "$O/host"
python3 -c 'import sys; sys.stdout.write("\1\1" + "".join(map(chr, range(32, 127))))' > "$O/dot"
lean --run "$H/../start/base.lean" "$O/w" "$O/dot" > "$O/image.new"; mv "$O/image.new" "$O/w/image"
