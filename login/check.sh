#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUT NANO: Lean checks login/lean-aes and the theorems of login/*.lean, in OUT/login/proofs. `lean` as in check.sh above.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); O=$(mkdir -p "$1/login/proofs/AES" && cd "$1/login/proofs" && pwd); export LEAN_PATH=$O
! grep -rnwE 'sorry|admit|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe' "$H" --include=*.lean
cp "$H"/lean-aes/AES/*.lean "$O/AES/"; cp "$H"/{Xts,Planes,Lanes,Rounds,Bytes,Keys,Expand,Sealed,Header}.lean "$O/"; { cat "$(cd "$2" && pwd)/Nano/Main/Prelude.lean"; echo "namespace Seal"; cat "$H/seal.lean"; echo "end Seal"; } > "$O/ProgramSeal.lean"; cd "$O"      # the text that nano compiles, as Lean reads it
for f in AES/{Basic,GF,SBox,Spec,Linear,RoundTrip,Vectors} Xts ProgramSeal Planes Lanes Rounds Bytes Keys Expand Sealed Header; do lean -o $f.olean $f.lean > $f.out 2>&1 || { cat $f.out; exit 1; }; done
printf 'import AES.Vectors\nimport Xts\nimport Header\n#print axioms AES.decrypt_encrypt\n#print axioms Xts.decrypt_encrypt\n#print axioms Xts.encrypt_decrypt\n#print axioms Xts.encrypt_injective\n#print axioms Xts.vector_10\n#print axioms AES.fips197_C3_encrypt\n#print axioms Seal.seal_is\n#print axioms Header.right_opens\n#print axioms Header.accepts_iff\n#print axioms Header.second_run\n#print axioms Header.refused\n#print axioms Header.opens\n#print axioms Header.full_injective\n' > Axioms.lean
lean Axioms.lean > axioms.txt; [ "$(wc -l < axioms.txt)" = 13 ]
python3 -c 'import re, sys; l = open("axioms.txt").read().splitlines(); assert all(set(re.search(r"\[(.*)\]", a)[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for a in l); print("ok   13 theorems, on no axioms but the usual three")'
