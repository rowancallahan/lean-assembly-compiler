#!/usr/bin/env bash
# nk_fe.sh [--check] : DEPFREE's per-program front-end certificate for nk (the analogue of C's CLean / C_lean_all).
#   1. extract_nk.py   nk's source = the `-- nk:begin`/`-- nk:end` regions of every nk file (NK_FILES, the same list
#                      and `m` as Depfree/SubsetCheck.lean)
#   2. lean_side.sh    Lean's elaborated, normalized Expr of every def (XOUT=true), on 4.35.0-rc3 (since the rc3
#                      migration, green 74d23956, nano's emitter and C's certificate target rc3; `==` on UInt64 goes
#                      through the rc3 instance). PREDEFS="y12": the one def whose `eq_def` Lean does not prove in
#                      30 min (leqCore's explicit-stack machine) is read via its pre-definition (lean_expr.lean N1,
#                      ELABORATOR output, not kernel-checked; as C's u40). All other defs: kernel-checked eq_def.
#   3. gen_leannk.py   -> bridge/Depfree/LeanNK.lean   (`ExprLeanNK.src`, `ExprLeanNK.defs`)   TRUSTED step, as for C
#   4. gen_stages.lean -> bridge/Depfree/NKStages.lean, NKLean.lean, NKEmit/NKTok/NKNonil/NKNum/NKLen.lean (stage literals;
#                      kernel checks, one per source chunk / per def, chained by the composition lemmas of
#                      Depfree/NKLex.lean and NKChunk.lean; `nk_lean`). Testing/notes/NK_CERT_SCALING.md
#      NK_FE_TARGET=Depfree.NKLean builds only the certificate (default: all of Depfree)
#   5. lake build Depfree; #print axioms ExprLeanNK.nk_lean (must be propext, Classical.choice, Quot.sound)
# --check: fail if the regenerated files differ from the committed ones (run after any change to nk's source; a
# stale certificate is a FAIL, the fix is to rerun without --check and commit). Prints PASS/FAIL, exit 1 on FAIL.
set -euo pipefail
R=$(cd "$(dirname "$0")/../../.." && pwd); cd "$R"
W=$(mktemp -d); G="bridge/Depfree/LeanNK.lean bridge/Depfree/NKStages.lean bridge/Depfree/NKEmit.lean bridge/Depfree/NKTok.lean bridge/Depfree/NKNonil.lean bridge/Depfree/NKNum.lean bridge/Depfree/NKLen.lean bridge/Depfree/NKLean.lean"
RC3=/root/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin
[ -d "$RC3" ] || RC3=$(dirname "$(ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc3 "$HOME/.elan/bin/lean" --print-prefix)/bin/lean")
python3 -I Testing/depfree/fe/extract_nk.py "$W/nk_src.lean"
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc3 XOUT=true PREDEFS="y12" Testing/nano/expr/lean_side.sh "$W/lean.S" "$W/nk_src.lean"
[ ! -s "$W/lean.S.x" ] || [ "$(wc -l < "$W/lean.S.x")" = "$(wc -l < "$W/lean.S")" ] || { echo "FAIL lean_side: Lean rejects a def"; exit 1; }
for f in $G; do cp "$f" "$W/$(basename "$f").old" 2>/dev/null || true; done
python3 -I Testing/depfree/fe/gen_leannk.py "$W/nk_src.lean" "$W/lean.S.x" bridge/Depfree/LeanNK.lean
( cd bridge && PATH=$RC3:$PATH lake build Depfree.NKChunk > "$W/chunk.log" 2>&1 ) || { tail -20 "$W/chunk.log"; echo "FAIL build NKChunk"; exit 1; }
( cd bridge && PATH=$RC3:$PATH lake env lean --run ../Testing/depfree/fe/gen_stages.lean "$W/nk_src.lean" \
    Depfree/NKStages.lean Depfree/NKLean.lean Depfree/NKEmit.lean \
    Depfree/NKTok.lean Depfree/NKNonil.lean Depfree/NKNum.lean Depfree/NKLen.lean )
if [ "${1:-}" = "--check" ]; then
  for f in $G; do cmp -s "$f" "$W/$(basename "$f").old" || { echo "FAIL $f is stale (nk's source changed): rerun nk_fe.sh and commit"; exit 1; }; done
fi
( cd bridge && PATH=$RC3:$PATH lake build ${NK_FE_TARGET:-Depfree} > "$W/build.log" 2>&1 ) || { tail -20 "$W/build.log"; echo "FAIL build"; exit 1; }
printf 'import Depfree.NKLean\n#print axioms ExprLeanNK.nk_lean\n' > bridge/Depfree/AxNK.lean
ax=$(cd bridge && PATH=$RC3:$PATH lake env lean Depfree/AxNK.lean); rm bridge/Depfree/AxNK.lean
echo "$ax"
[ "$ax" = "'ExprLeanNK.nk_lean' depends on axioms: [propext, Classical.choice, Quot.sound]" ] || { echo "FAIL axioms"; exit 1; }
echo "PASS nk front end: emitXs (nk source, $(wc -c < "$W/nk_src.lean") bytes) = Lean's Expr for all $(wc -l < "$W/lean.S") defs"
