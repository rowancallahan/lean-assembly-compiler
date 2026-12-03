#!/usr/bin/env bash
# usage: run.sh SHIM B2.bin probes/*.lean  -> "name ACCEPT|REJECT bytes"
S=$1; B=$2; shift 2
for p in "$@"; do n=$(basename $p .lean); k=$(qemu-riscv64 $S $B < $p 2>/dev/null | wc -c); echo "$n $([ $k -gt 0 ] && echo ACCEPT || echo REJECT) $k"; done
