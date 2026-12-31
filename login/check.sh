#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUT: Lean checks login/lean-aes and the theorems of login/*.lean, in OUT/login/proofs. `lean` as in check.sh above.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); O=$(mkdir -p "$1/login/proofs/AES" && cd "$1/login/proofs" && pwd); export LEAN_PATH=$O
! grep -rnwE 'sorry|admit|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe' "$H" --include=*.lean
cp "$H"/lean-aes/AES/*.lean "$O/AES/"; cp "$H/Xts.lean" "$O/"; cd "$O"
for f in AES/{Basic,GF,SBox,Spec,Linear,RoundTrip,Vectors} Xts; do lean -o $f.olean $f.lean; done
printf 'import AES.Vectors\nimport Xts\n#print axioms AES.decrypt_encrypt\n#print axioms Xts.decrypt_encrypt\n#print axioms Xts.encrypt_decrypt\n#print axioms Xts.encrypt_injective\n#print axioms Xts.vector_10\n#print axioms AES.fips197_C3_encrypt\n' > Axioms.lean
lean Axioms.lean > axioms.txt; [ "$(wc -l < axioms.txt)" = 6 ]
python3 -c 'import re, sys; l = open("axioms.txt").read().splitlines(); assert all(set(re.search(r"\[(.*)\]", a)[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for a in l); print("ok   6 theorems, on no axioms but the usual three")'
