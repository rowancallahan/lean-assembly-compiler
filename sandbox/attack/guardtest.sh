#!/usr/bin/env bash
set -euo pipefail
echo "before guard"
[ "WRONGCOMMIT" = "RIGHTCOMMIT" ] && echo "guard-body ran"
echo "AFTER GUARD: script continued past a failed version check"
