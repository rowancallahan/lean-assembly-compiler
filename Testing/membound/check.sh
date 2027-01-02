#!/usr/bin/env bash
# Testing/membound/check.sh [rv] [arm] [x86] (default: all): elaborate the files here (not part of any lake build) and
# show their axioms.  Each machine needs its model next to the repository (../deps), as for its headline theorem.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); G=$(cd "$H/../.." && pwd); S="$H/../startwitness"
python3 "$H/gen_sparse.py"; git -C "$G" diff --exit-code -- "$H/SparseParser.lean" "$H/SparseX86.lean"  # the committed files are the generator's
common=("$S/Common" "$H/Sparse/Attr" "$H/Sparse" "$H/SparseParser" "$H/Push" "$H/Space" "$H/Parse" "$H/Mean" "$H/Serve")
NANO="Nano.Main.ParCapBnd Nano.Parser.Par1 Nano.Main.TopOn Nano.Tests.MainCert Nano.Tests.MainWitness Spec.Loader Nano.Run.ReturnTo"
run() { # run DIR "LAKE OPTIONS" "TARGETS" FILE...
  local dir=$1 opt=$2 targets=$3 O f R n; shift 3; O=$(mktemp -d); mkdir "$O/Sparse"
  cd "$G/$dir"
  lake $opt build $targets > "$O/build.log" || { cat "$O/build.log"; exit 1; }
  for f in "${common[@]}" "$@"; do
    case $f in "$S"/*) R="$S"; n=${f#"$S/"} ;; *) R="$H"; n=${f#"$H/"} ;; esac
    lake $opt env bash -c "LEAN_PATH='$O':\$LEAN_PATH lean -R '$R' -o '$O/$n.olean' '$f.lean'" > "$O/$n.log" || { cat "$O/$n.log"; exit 1; }
    if grep -q "sorry" "$O/$n.log"; then cat "$O/$n.log"; echo "FAIL: sorry"; exit 1; fi
    # the Sail model has some 150 axioms of its own: count them
    python3 -c 'import re,sys
for n,a in re.findall(r"\x27(\S+)\x27 depends on axioms: \[(.*?)\]", open(sys.argv[1]).read(), re.S):
    a=[x.strip() for x in a.split(",")]
    print(n, len(a), "axioms:", a if len(a) < 8 else [x for x in a if x in ("sorryAx","propext","Classical.choice","Quot.sound","Lean.ofReduceBool","Lean.trustCompiler")])' "$O/$n.log"
  done
  # `..._correct_serves`: the headline of its machine beside CompileServes, pinned as the headline is (PIN=--pin: rewrite it, only after the owner approved the change)
  case ${n} in OnRv|Planted) R="OnRv compileC";; OnArm) R="OnArm compileNano";; OnX86) R="OnX86 compileNanoX86";; *) echo "no pin for $n"; exit 1;; esac
  printf '#!/usr/bin/env bash\n[ "$1 $2" = "env lean" ] || exit 1; exec lake %s env bash -c "LEAN_PATH=%s:\\$LEAN_PATH lean $3"\n' "$opt" "$O" > "$O/lake_here"; chmod +x "$O/lake_here"
  "$G/Testing/scripts/headline_pin.sh" ${PIN:-} "$O/lake_here" "${R% *}" "MemBound.${R#* }_correct_serves" > "$O/pin.log" || { cat "$O/pin.log"; exit 1; }
  grep -v "^REPORT " "$O/pin.log"
}
for m in "${@:-rv arm x86}"; do
  for t in $m; do
    case $t in
      rv) run . "" "$NANO Spec.RiscvMachine Nano.Main.RvTop" "$S/Riscv" "$H/OnRv" "$H/Planted" ;;
      arm) run Main "-f lakefile-arm.toml --packages=lake-packages-arm.json" \
             "$NANO Spec.ARM.DeepMind Blocks.ArmDMRelease" "$S/Arm" "$H/OnArm" ;;
      x86) run Main "-f lakefile-x86.toml --packages=lake-packages-x86.json" \
             "$NANO Spec.X86.Kraken X86K.XRelease" "$S/X86" "$H/SparseX86" "$H/OnX86" ;;
      *) echo "unknown machine $t"; exit 2 ;;
    esac
  done
done
echo "membound: all passed"
