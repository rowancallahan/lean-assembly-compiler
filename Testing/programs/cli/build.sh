#!/usr/bin/env bash
# build.sh OUTDIR [TOOL ..]: compiles tools/*.lean with nano (B2.bin run by nanorun) and its x86-64 translator into programs OUTDIR/TOOL. No Lean needed. UNPROVEN GLUE around the compiler.
# A tool's line `-- lib: Text Args` puts lib/Text.lean and lib/Args.lean in front of it. Tools run in parallel. A TOOL that is not in tools/ is looked for in unproved/: programs without a proof yet, which are built only if they are named. Without TOOL: all, and OUTDIR/nanobox, one program with all of them (`nanobox grep W`); OUTDIR/box has links with the tools' names.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd); export V=$H/../../nano/v2self; export O=$(mkdir -p "$1" && cd "$1" && pwd); shift
mkdir -p "$O/w"; cc -O2 "$V/run/nanorun.c" -o "$O/w/nanorun"
[ -s "$O/w/jx86.bin" ] || { python3 "$V/native_x86/build_jx86.py" > /dev/null; "$O/w/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$O/w/jx86.bin" 1024 2> "$O/w/jx86.log"; }
all=; [ $# -gt 0 ] || all=1; [ $# -gt 0 ] || set -- $(cd "$H/tools" && ls *.lean | sed 's/\.lean$//')
one() { set -euo pipefail; t=$1; f=$H/tools/$t.lean; [ -f "$f" ] || f=$H/unproved/$t.lean; s=$O/w/$t.lean; rm -f "$O/w/$t".*
  opt() { sed -n "s/^-- $1: //p" "$f" | grep . || echo "$2"; }
  { for l in $(opt lib ""); do cat "$H/lib/$l.lean"; done; cat "$f"; } > "$s"
  "$O/w/nanorun" "$V/B2.bin" "$s" "$O/w/$t.rv" 600 2> "$O/w/$t.log" || true
  [ -s "$O/w/$t.rv" ] || { echo "nano refuses $t: $(tail -1 "$O/w/$t.log")"; exit 1; }
  "$O/w/nanorun" "$O/w/jx86.bin" "$O/w/$t.rv" "$O/w/$t.x86" 1024 2> "$O/w/$t.xlog"; [ -s "$O/w/$t.x86" ]
  F=$(opt files 0); S=; case $F in after*) S=${F#after }; F=-2;; esac; L=$(opt status no); L=${L/first/1}; L=${L/last/2}; L=${L/reason/3}; L=${L/both/4}; yes() { grep -c "^-- $1: $2" "$f" || true; }
  echo "T($t, \"$O/w/$t.x86\", $(yes stdin yes), $(opt empty 0), ${F/all/-1}, ${L/no/0}, $(yes args count), $(yes names yes), \"$S\")" > "$O/w/$t.inc"
  cc -O2 -DTABLE_FILE="\"$O/w/$t.inc\"" "$H/cli_x86.c" -o "$O/$t"
  echo "$t: $(stat -c %s "$O/w/$t.x86") bytes of code"; }
export -f one
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'one {}'
[ ! -f "$O/w/test.inc" ] || ln -sf test "$O/["
# all tools in one program that picks one by its name
[ -z "$all" ] || { for t; do cat "$O/w/$t.inc"; done > "$O/w/nanobox.table"; cc -O2 -DTABLE_FILE="\"$O/w/nanobox.table\"" "$H/cli_x86.c" -o "$O/nanobox"; mkdir -p "$O/box"; for t; do ln -sf ../nanobox "$O/box/$t"; [ $t != test ] || ln -sf ../nanobox "$O/box/["; done; echo "nanobox: $# tools, $(stat -c %s "$O/nanobox") bytes"; }
