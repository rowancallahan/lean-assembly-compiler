#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# real.sh OUT LEANDIR NANO: Tool.lean, about the tables that nano's boxtables and boxgates make, and one run of the two compiled programs. After check.sh of the main directory (which made LEANDIR) and level/check.sh OUT. Needs gcc.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd) N=$(cd "$3" && pwd); bash "$H/../code/at.sh" "$N" cdec48c6ded4c0fd603a08db4990624773d4cbe3
cd "$O"; cp "$H"/{Tool,real}.lean .; MORE=$L bash "$H/../one.sh" Tool; LEAN_PATH=.:$L lean --run "$H/../there.lean" Tool; LEAN_PATH=.:$L "$H/../pins/pins.sh" tool
mkdir -p nano bin; cp "$N"/Testing/programs/drivers/nano/{boxtables,boxgates}.lean nano; "$N/Testing/programs/drivers/build.sh" bin "$PWD/nano" > bin.log
LEAN_PATH=.:$L lean --run real.lean ./bin
