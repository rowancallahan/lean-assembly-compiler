#!/usr/bin/env bash
# run.sh prog input output : run a program on ARM. prog is a .lean file (compiled first) or ARM code from compile.sh.
# Prints the status line (0 ok, 1 ok + empty, -12 out of work memory, -105 buffer capacity) on stderr. UNPROVEN glue.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
[ $# -eq 3 ] || { echo "usage: run.sh prog.lean|prog.arm input output" >&2; exit 2; }
P=$1
case $P in *.lean) "$D/compile.sh" "$P" > "$T/prog"; P=$T/prog ;; esac
case $(uname -m) in arm64|aarch64) Q="" ;; *) Q=$(command -v qemu-aarch64-static || command -v qemu-aarch64) ;; esac
$Q "$D/shim_arm" "$P" < "$2" > "$3"
