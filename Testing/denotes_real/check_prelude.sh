#!/bin/bash
# THE ONE CHECK: `Close.PreludeOk pre envPre` for pre = closePre tinyg (acc: con-leche --verified accepts; ok: PreOk = true).
# Exits nonzero on any failure, hash mismatch or constant-count mismatch. Run from anywhere; needs the rc3 toolchain and `lake build Joint` in Main/.
# Optional: REEXPORT=1 re-exports TinyG.lean with leanexport and checks its sha256 equals the committed tinyg.ndjson (R5).
# PINNED SOURCES: TinyG.lean is the source of the pinned export tinyg.ndjson (EXP_TINYG); the other Tiny*.lean and
# genl/*.lean are the sources of the other committed exports. Any edit of these files, including renames of
# (deprecated) lemma names in proofs, changes the exported terms: it requires re-export and re-pin (new EXP_TINYG,
# EXPECTED_CONSTS, a new con-leche run). Gate: main_checks.sh steps `prelude` and `prelude_reexport`.
set -e
# NOTE: run on a CLEAN lake build (see Testing/TRUST.md); a stale incremental olean once failed leanchecker/con-leche.
H=$(cd "$(dirname "$0")" && pwd); cd $H/../../Main
EXP_TINYG=f5f477aa0732be0b6623e716844462dedbbc2bccbd5a1a09bd19ccbbf293235d
EXP_PRELUDEX=${EXP_PRELUDEX:-569db36c265bfb614d663bbdd7a69dbf37670ff068f67dbbeb0dea6b5d9323a8}
export EXPECTED_CONSTS=${EXPECTED_CONSTS:-2892}
chk() { [ "$(sha256sum "$1" | cut -d' ' -f1)" = "$2" ] || { echo "FAIL: sha256 mismatch for $1 (got $(sha256sum "$1" | cut -d' ' -f1))"; exit 1; }; echo "sha256 ok: $1"; }
chk $H/tinyg.ndjson $EXP_TINYG
chk ../bridge/Bridge/Close/PreludeX.lean $EXP_PRELUDEX
sha256sum ../bridge/Bridge/Close/Prelude.lean
echo "con-leche commit: $(git -C ../bridge/.lake/packages/con-leche rev-parse HEAD)"
if [ -n "$REEXPORT" ]; then
  T=$(mktemp -d); cp $H/TinyG.lean $T/; ( cd $T && lean -o TinyG.olean TinyG.lean )
  R=$(sed -n 4p $T/TinyG.lean | sed 's/.*lean4export TinyG -- //')
  LEAN_PATH=$T:$(dirname $(dirname $(readlink -f $(which lean))))/lib/lean leanexport TinyG -- $R > $T/tinyg.ndjson
  chk $T/tinyg.ndjson $EXP_TINYG; echo "re-export of TinyG.lean reproduces tinyg.ndjson"
fi
TINYG=$H/tinyg.ndjson lake env lean $H/CheckPrelude.lean
