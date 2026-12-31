#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# at.sh DIR COMMIT: stops with an error if DIR is not a checkout of this commit, or if a file of it was changed. Written as `if`: a line `[ .. ] && ..` does not stop a script under `set -e` when its first half is false.
set -euo pipefail
have=$(git -C "$1" rev-parse HEAD)
if [ "$have" != "$2" ]; then echo "WRONG COMMIT: $1 is at $have, not at $2" >&2; exit 1; fi
if [ -n "$(git -C "$1" status --porcelain -uno)" ]; then echo "WRONG COMMIT: files of $1 were changed" >&2; exit 1; fi
