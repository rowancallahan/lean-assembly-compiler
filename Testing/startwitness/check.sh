#!/usr/bin/env bash
# Testing/startwitness/check.sh [rv] [x86] [arm] [rvend] (default: rv x86 arm): elaborate the start witnesses (not part of any lake build)
# and show their axioms.  Each machine needs its model next to the repository (../deps), as for its headline theorem.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../.." && pwd)
run() { # run DIR "LAKE OPTIONS" "TARGETS" FILE...
  local dir=$1 opt=$2 targets=$3 O; shift 3; O=$(mktemp -d)
  cd "$G/$dir"
  lake $opt build $targets > "$O/build.log" || { cat "$O/build.log"; exit 1; }
  for f in Common "$@"; do
    lake $opt env bash -c "LEAN_PATH='$O':\$LEAN_PATH lean -R '$H' -o '$O/$f.olean' '$H/$f.lean'" > "$O/$f.log" || { cat "$O/$f.log"; exit 1; }
    if grep -q "sorry" "$O/$f.log"; then cat "$O/$f.log"; echo "FAIL: sorry"; exit 1; fi
    # the Sail model has some 150 axioms of its own: count them, list the others
    python3 -c 'import re,sys
for n,a in re.findall(r"\x27(\S+)\x27 depends on axioms: \[(.*?)\]", open(sys.argv[1]).read(), re.S):
    a=[x.strip() for x in a.split(",")]
    print(n, len(a), "axioms:", a if len(a) < 8 else [x for x in a if x in ("sorryAx","propext","Classical.choice","Quot.sound","Lean.ofReduceBool","Lean.trustCompiler")])' "$O/$f.log"
  done
}
for m in "${@:-rv x86 arm}"; do
  for n in $m; do
    case $n in
      rv) run . "" "Spec.Loader Spec.RiscvMachine Nano.Run.ReturnTo" Riscv ;;
      rvend) run . "" "Spec.Loader JointCloseRV Nano.Tests.AuditWitness" Riscv EndRv ;;  # builds the RISC-V headline (long the first time)
      x86) run Main "-f lakefile-x86.toml --packages=lake-packages-x86.json" "Spec.Loader Spec.X86.Kraken X86K.M1Top Nano.Run.ReturnTo" X86 EndX86 ;;
      arm) run Arm/apc "" "Spec.Loader Spec.ARM.DeepMind Nano.Run.ReturnTo" Arm ;;
      *) echo "unknown machine $n"; exit 2 ;;
    esac
  done
done
