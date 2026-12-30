#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# text.sh [CHANGE]: the text of the program `change`: what wanted.lean needs of nano/path.lean, wanted.lean, change.lean (or CHANGE, for planted mistakes)
set -euo pipefail; H=$(cd "$(dirname "$0")" && pwd); P=$H/../../nano/path.lean
sed -n '/^-- the first c in/,/^-- where the 15 bytes/p' "$P" | sed '$d'; sed -n '/^-- `12:`/,/^def m /p' "$P" | sed '$d'; cat "$H/wanted.lean" "${1:-$H/change.lean}"
