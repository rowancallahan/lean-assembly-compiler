#!/usr/bin/env bash
# run.sh OUT [LIST]: rflcheck on every kernel and CLI tool (or the `kind name` lines of the file LIST); OUT/NAME.log has each result, OUT/summary.txt one line per program
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1" && cd "$1" && pwd)
list=${2:-}
P=$H/../programs
one() { set -uo pipefail; kind=$1; t=$2; files=()
  if [ $kind = cli ]; then for l in $(sed -n 's/^-- lib: //p' $P/cli/tools/$t.lean); do files+=($P/cli/lib/$l.lean); done; files+=($P/cli/tools/$t.lean)
  else files=($P/kernels/$t.lean); grep -q '^-- lib: math' $files && files=($H/../../Nano/Lib/Math.lean "${files[@]}"); fi
  s=$(date +%s); "$H/rflcheck.py" ${RFL_ARGS:-} $O/$kind-$t "${files[@]}" > $O/$kind-$t.log 2>&1; e=$(date +%s)
  echo "$kind $t $(grep '^RESULT' $O/$kind-$t.log || echo 'RESULT crash') total_seconds $((e - s))"; }
export -f one; export P
{ if [ -n "$list" ]; then cat "$list"; else ls $P/kernels/*.lean | sed 's/.*\//kernel /; s/\.lean$//'; ls $P/cli/tools/*.lean | sed 's/.*\//cli /; s/\.lean$//'; fi; } |
  xargs -P ${RFL_JOBS:-1} -n 2 bash -c 'one "$0" "$1"' | sort > $O/summary.txt
cat $O/summary.txt
