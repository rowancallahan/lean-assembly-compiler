#!/bin/bash
# TRIAL: gate.sh fast|full: the proof tool's own gate. Stops with a non-zero exit at the first step that fails.
# fast: a sample of every set, under 3 minutes on 4 cores once the modules are built. full: every set (about 45 minutes). Env: J = jobs (4); ONLY = the name of one step (gate_faults.py).
set -euo pipefail
M=${1:?usage: gate.sh fast|full}; H=$(cd "$(dirname "$0")" && pwd); cd "$H"; J=${J:-4}; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; T0=$SECONDS; RAN=0
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$H/lean-toolchain")}   # in a folder without lean-toolchain elan would take the machine's default Lean, or none
case $M in fast) G=9 E=5 K=13 PR=50 FZ=24 NF=16 OR=20 NW=40 NS=100 EN=120 SU=400;; full) G=1 E=1 K=1 PR=1 FZ=1500 NF=250 OR=400 NW=1000 NS=2500 EN=4 SU=8;; *) echo "gate.sh fast|full" >&2; exit 2;; esac
# a step function must say `|| return 1`: `set -e` has no effect in it, because step runs it in an `if`
step() { local t=$SECONDS n=$1; shift; [ -z "${ONLY:-}" ] || [ "$ONLY" = "$n" ] || return 0; RAN=$((RAN + 1)); if "$@" > "$W/log" 2>&1; then echo "ok   $n ($((SECONDS - t)) s): $(tail -1 "$W/log" | cut -c1-150)"; else echo "FAIL $n"; tail -30 "$W/log"; exit 1; fi; }
refuse() { # every program here must get a clear error and no theorem
  one() { o=$(NORUN=1 ./prove.sh gen "$1" "$W/r/$(basename "$1" .lean)" 2>&1) && { echo "PROVED, must be refused: $1"; return 1; }
    grep -q "error: nano_prove: " <<< "$o" && ! grep -q "kernel refuses" <<< "$o" || { echo "no clear error: $1"; echo "$o"; return 1; }; }
  export -f one; export W; ls refuse/*.lean | xargs -P "$J" -I{} bash -c 'one {}' || return 1
  # a carriage return without a line feed (LaySpec.crLf, TextFast.crN), made here since an editor would repair the file; the same text with both is proved
  local n o m='def m (x : List UInt8) : List UInt8 := put [] 7'; mkdir -p "$W/cr"; printf -- '-- a\r\n%s\r\n' "$m" > "$W/cr/ok.lean"
  printf -- '-- a\rb\n%s\n' "$m" > "$W/cr/line.lean"; printf '/- a\rb -/\n%s\n' "$m" > "$W/cr/block.lean"; printf -- '%s\n-- a\r' "$m" > "$W/cr/last.lean"
  ./prove.sh check "$W/cr/ok.lean" "$W/r/crok" || return 1
  for n in line block last; do o=$(./prove.sh check "$W/cr/$n.lean" "$W/r/cr$n" 2>&1) && { echo "PROVED, must be refused: a lone carriage return ($n)"; return 1; }
    grep -q "nano's front end rejects the text: layout" <<< "$o" || { echo "another error: $n"; echo "$o"; return 1; }; done
  echo "$(ls refuse/*.lean | wc -l) programs and 3 texts refused with a clear error"; }
natset() { ls nat/*.lean narrow/LineLet.lean | xargs -P "$J" -I{} bash -c './prove.sh gen {} "$W/n/$(basename {} .lean)" || { echo "FAILED {}"; exit 255; }' || return 1; echo "$(ls nat/*.lean narrow/LineLet.lean | wc -l) programs proved and run"; }
forms() { python3 pgforms.py "$W/fm" "$J"; }; export W
step "build" lake build ProofGen NatRules Oracle Nano.Main.Compile Nano.Main.NativeNano
export PGLIB=$W/lib; cp -r .lake/build/lib/lean "$PGLIB"        # a copy: an edit during the run cannot change it
step "the stages of nano, by name (compiled/)" compiled/stages.sh "$W/st"
step "must be refused" refuse
step "Nat / Int programs, text check in the kernel" natset
EVERY=$G step "structures, enums, Option, do" python3 pgcases.py gen "$W/g" "$J"
EVERY=$E step "examples" python3 pgcases.py check "$W/e" "$J" example
EVERY=$K step "kernels" python3 pgcases.py check "$W/k" "$J" kernel
EVERY=$PR NANO_TEXT=skip step "probes" python3 pgcases.py check "$W/p" "$J" probe
step "oracle: structure pairs, examples, kernels, damaged pairs" python3 oracle_test.py $OR
step "structures read by nano itself" python3 structprogs.py "$W/sp" 7000 $NS "$J"
step "enums read by nano itself" python3 enumprogs.py "$W/ep" $EN "$J"
step "types with fields and Option read by nano itself" python3 sumprogs.py "$W/su" $SU "$J"
step "fuzz" python3 pgfuzz.py "$W/f" 7 $FZ "$J"
step "loops by match, buffers handed on" python3 newforms.py "$W/nf" 1 $NW "$J"
step "lists taken apart or built" python3 listprogs.py "$W/li" "$J"   # its line says how many are compiled but NOT PROVED
step "attack: lists and texts" python3 listattack.py "$W/la" "$J"        # pairs of programs with different values: no theorem
step "fuzz Nat" python3 ../nattrial/natfuzz.py 1000 $NF "$J"
step "fuzz Int" python3 ../nattrial/intfuzz.py 2000 $NF "$J"
if [ "$M" = full ]; then step "ordinary Lean forms" forms; step "one token changed" python3 sab.py "$W/s" 60
  step "Nat / Int helpers damaged" bash ../nattrial/sab.sh; step "Nat / Int operations on edge values" python3 ../nattrial/ops.py "$J"; fi
unset PGLIB; step "one command, three targets" ./nanoc.sh nat/Gap.lean "$W/c"
[ -z "${ONLY:-}" ] || { [ $RAN = 1 ] || { echo "no step has the name $ONLY"; exit 2; }; echo "only: $ONLY"; exit 0; }
[ $RAN = $([ $M = full ] && echo 23 || echo 19) ] || { echo "$RAN steps ran"; exit 1; }
echo "gate $M: all steps ok, $((SECONDS - T0)) s"
