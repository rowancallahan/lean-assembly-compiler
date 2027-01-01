#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUTDIR [NANO]: checks every Lean file: nano's tools as they are at its fixed commit, spec/ and proofs/. NANO: a worktree of nano (default ../nano).
# Fails at the first mistake, a `sorry`, or an axiom beyond Lean's three. Only what changed, and what stands on it, is checked again; four files at a time.
set -euo pipefail
cd "$(dirname "$0")"; N=$(cd "${2:-../nano}" && pwd); O=$(mkdir -p "$1" && cd "$1" && pwd)
put() { cat > "$O/$1.new"; if cmp -s "$O/$1.new" "$O/$1"; then rm "$O/$1.new"; else mv "$O/$1.new" "$O/$1"; fi; }
./spec/tools.sh "$N" | put Tools.lean; ./spec/fonts.py "$N" | put Fonts.lean
for p in step pixels path; do n=Program${p^}; { echo "import Tools"; echo "namespace ${p^}"; cat nano/$p.lean; echo "end ${p^}"; } | put $n.lean; done      # the text that nano compiles; the pieces of lib/ in front of it are in Tools
F=$N/Testing/programs/drivers; { echo "import Tools"; echo "namespace Fat"; cat "$F/nano/fat.lean" "$F/proofs/lib/Num.lean" "$F/proofs/fat.lean"; echo "end Fat"; } | put ProgramFat.lean      # nano's, with its theorem
{ echo "import Tools"; echo "namespace Box"; sed -n '/^def word /p; /^def bit /p' "$F/proofs/lib/Words.lean"; sed -n '/^structure Page/,/^def translate/p; /^theorem walk_absent/,/^end/{/^end/!p}' "$F/proofs/boxtables.lean" | sed '/^theorem walk_absent/i variable (mem : Nat → UInt8) (va : Nat)'; echo "end Box"; } | put PageWalk.lean      # how nano reads page tables
{ echo "import ProgramFat"; echo "namespace Dir"; echo "open Fat"; cat nano/dir.lean; echo "end Dir"; } | put ProgramDir.lean
{ echo "import Tools"; echo "namespace Entries"; cat nano/list.lean; echo "end Entries"; } | put ProgramList.lean
{ echo "import Tools"; echo "namespace Once"; cat nano/once.lean; echo "end Once"; } | put ProgramOnce.lean
for p in drive swap; do { echo "import Tools"; echo "namespace ${p^}"; cat nano/$p.lean; echo "end ${p^}"; } | put Program${p^}.lean; done
{ echo "import Tools"; echo "namespace Parse"; cat nano/parse.lean; echo "end Parse"; } | put ProgramParse.lean
{ echo "import Tools"; echo "namespace Tree"; cat nano/tree.lean; echo "end Tree"; } | put ProgramTree.lean
{ echo "import ProgramWanted"; echo "namespace Change"; echo "open Wanted (wanted)"; cat files/nano/change.lean; echo "end Change"; } | put ProgramChange.lean
{ echo "import ProgramPath"; echo "namespace Wanted"; echo "open Path"; cat files/nano/wanted.lean; echo "end Wanted"; } | put ProgramWanted.lean
for p in hex sha256sum cmp du help; do { echo "import Tools"; echo "namespace Tool.$p"; cat nano/$p.lean; echo "end Tool.$p"; } | put Program${p^}.lean; done
{ echo "import ProgramDir"; echo "set_option maxRecDepth 100000"; echo "namespace Dir.Long"; sed -n '/^\/-! ### Sectors/,/^\/-- `nx` never/p' code/dir_room.txt | sed '$d; s/NanoUser\.\(di\|zer\|zs\|ent\|ens\|wr\|cl\|dry\)\b/Dir.\1/g; s/NanoUser\./Fat./g'; echo "end Dir.Long"; } | put Chains.lean      # no cluster twice: the same proof as in code/, about our functions
sed '/^def main/,$d; /^\/-- base.lean CODEDIR/d' start/base.lean | put BaseCode.lean      # the machine code of the base, without what writes it to a file
sed '/^def main/,$d' files/process/rounds.lean | put RoundsCode.lean      # the machine code of the rounds, without what writes it to a file
{ echo "import Tools"; echo "namespace Sys"; cat sandbox/sys.lean; echo "end Sys"; } | put ProgramSys.lean      # the sandbox
{ echo "import Tools"; echo "namespace Show"; cat sandbox/show.lean; echo "end Show"; } | put ProgramShow.lean
{ echo "import Tools"; echo "namespace Words"; cat sandbox/words.lean; echo "end Words"; } | put ProgramWords.lean
{ echo "import Machine"; echo "namespace Sand.Code"; echo "open _root_.Code"; sed '/^-- PREP$/,$d' sandbox/base.lean; echo "end Sand.Code"; cat code/sand.txt; sed -n '/^def exec : /,/| \.even => \.bad$/p' proofs/Machine.lean; echo "end Sand"; } | put SandCode.lean      # the base of the sandbox as machine code, and the short processor of proofs/Machine.lean for it
{ echo "namespace Box"; cat "$N/Nano/Main/Prelude.lean" "$F/nano/boxtables.lean" "$F/../cli/proofs/Common.lean" "$F"/proofs/lib/{Num,Place,Blocks,Words}.lean "$F/proofs/boxtables.lean"; echo "end Box"; } | put BoxTables.lean      # nano's page tables for ring 3, with their theorem
{ echo "namespace Gat"; cat "$N/Nano/Main/Prelude.lean" "$F/nano/boxgates.lean" "$F/../cli/proofs/Common.lean" "$F"/proofs/lib/{Num,Place,Blocks,Words}.lean "$F/proofs/boxgates.lean"; echo "end Gat"; } | put BoxGates.lean      # and its gates
names="ProgramChange ProgramWanted RoundsCode SandCode BoxTables BoxGates ProgramSys ProgramShow ProgramWords Chains PageWalk BaseCode Tools Fonts ProgramStep ProgramPixels ProgramFat ProgramDir ProgramPath ProgramList ProgramOnce ProgramTree ProgramDrive ProgramSwap ProgramHex ProgramSha256sum ProgramCmp ProgramDu ProgramHelp ProgramParse"; for f in spec/*.lean files/*.lean proofs/*.lean; do n=$(basename "$f" .lean); put "$n.lean" < "$f"; names+=" $n"; done
# a name stands for one file only, also those of code/, which are not checked here
twice=$( (printf '%s\n' $names; ls code/*.lean | xargs -n1 basename | sed 's/\.lean$//') | sort | uniq -d); [ -z "$twice" ] || { echo "FAIL: two files with the name" $twice; exit 1; }
{ echo "all: $(printf '%s.olean ' $names)"; for n in $names; do echo "$n.olean: $n.lean one.sh $(sed -n '/^import Lean$/d; s/^import //p' "$O/$n.lean" | sed 's/$/.olean/' | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$n"; done; } | put Makefile
put one.sh < one.sh
make -s -C "$O" -j4
LEAN_PATH=$O lean --run there.lean $names
LEAN_PATH=$O ./pins/pins.sh check
