#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUTDIR [NANO]: checks every Lean file: nano's tools as they are at its fixed commit, spec/ and proofs/. NANO: a worktree of nano (default ../nano); beside it, in nano-tools, one of its branch keep_round1_tools, at the commit in spec/more.sh.
# Fails at the first mistake, a `sorry`, or an axiom beyond Lean's three. Only what changed, and what stands on it, is checked again; four files at a time.
set -euo pipefail
cd "$(dirname "$0")"; N=$(cd "${2:-../nano}" && pwd); O=$(mkdir -p "$1" && cd "$1" && pwd)
put() { cat > "$O/$1.new"; if cmp -s "$O/$1.new" "$O/$1"; then rm "$O/$1.new"; else mv "$O/$1.new" "$O/$1"; fi; }
./spec/tools.sh "$N" | put Tools.lean; ./spec/fonts.py "$N" | put Fonts.lean
MORE="grep sed diff patch comm join paste tr printf tsort"; for t in $MORE; do ./spec/more.sh "$N/../nano-tools" $t | put More${t^}.lean; done      # for the shell; on no screen yet
for p in step pixels path; do n=Program${p^}; { echo "import Tools"; echo "namespace ${p^}"; cat nano/$p.lean; echo "end ${p^}"; } | put $n.lean; done      # the text that nano compiles; the pieces of lib/ in front of it are in Tools
F=$N/Testing/programs/drivers; { echo "import Tools"; echo "namespace Fat"; cat "$F/nano/fat.lean" "$F/proofs/lib/Num.lean" "$F/proofs/fat.lean"; echo "end Fat"; } | put ProgramFat.lean      # nano's, with its theorem
{ echo "import Tools"; echo "namespace Box"; sed -n '/^def word /p; /^def bit /p' "$F/proofs/lib/Words.lean"; sed -n '/^structure Page/,/^def translate/p; /^theorem walk_absent/,/^end/{/^end/!p}' "$F/proofs/boxtables.lean" | sed '/^theorem walk_absent/i variable (mem : Nat → UInt8) (va : Nat)'; echo "end Box"; } | put PageWalk.lean      # how nano reads page tables
{ echo "import ProgramFat"; echo "namespace Dir"; echo "open Fat"; cat nano/dir.lean; echo "end Dir"; } | put ProgramDir.lean
{ echo "import Tools"; echo "namespace Entries"; cat nano/list.lean; echo "end Entries"; } | put ProgramList.lean
{ echo "import Tools"; echo "namespace Once"; cat nano/once.lean; echo "end Once"; } | put ProgramOnce.lean
for p in drive swap; do { echo "import Tools"; echo "namespace ${p^}"; cat nano/$p.lean; echo "end ${p^}"; } | put Program${p^}.lean; done
{ echo "import Tools"; echo "namespace Parse"; cat nano/parse.lean; echo "end Parse"; } | put ProgramParse.lean
{ echo "import Tools"; echo "namespace Glob"; cat nano/glob.lean; echo "end Glob"; } | put ProgramGlob.lean
# the programs of nano/next: what they have in common, and each of them; `puts` is new in the prelude of the nano that compiles them
{ echo "import Tools"; echo "def puts (o : List UInt8) (s : String) : List UInt8 := o ++ s.toUTF8.data.toList"; echo "namespace Brain"; cat nano/next/lib/{Records,Brain}.lean; echo "end Brain"; } | put ProgramBrain.lean
{ echo "import ProgramBrain"; echo "namespace Script"; echo "open Brain"; cat nano/next/shell.lean; echo "end Script"; } | put ProgramShell.lean
{ echo "namespace NextBase"; python3 nano/next/base.py | sed -n '/^def names/p'; echo "end NextBase"; } | put NextNames.lean      # the order of the programs in the next base
{ echo "import ProgramBrain"; echo "namespace Show"; echo "open Brain"; cat nano/next/step.lean; echo "end Show"; } | put ProgramShow.lean
{ echo "import ProgramBrain"; echo "namespace Call"; echo "open Brain"; cat nano/next/call.lean; echo "end Call"; } | put ProgramCall.lean
{ echo "import Tools"; echo "namespace Tree"; cat nano/tree.lean; echo "end Tree"; } | put ProgramTree.lean
for p in hex sha256sum cmp du help; do { echo "import Tools"; echo "namespace Tool.$p"; cat nano/$p.lean; echo "end Tool.$p"; } | put Program${p^}.lean; done
{ echo "import ProgramDir"; echo "set_option maxRecDepth 100000"; echo "namespace Dir.Long"; sed -n '/^\/-! ### Sectors/,/^\/-- `nx` never/p' code/dir_room.txt | sed '$d; s/NanoUser\.\(di\|zer\|zs\|ent\|ens\|wr\|cl\|dry\)\b/Dir.\1/g; s/NanoUser\./Fat./g'; echo "end Dir.Long"; } | put Chains.lean      # no cluster twice: the same proof as in code/, about our functions
sed '/^def main/,$d; /^\/-- base.lean CODEDIR/d' start/base.lean | put BaseCode.lean      # the machine code of the base, without what writes it to a file
names="Chains PageWalk BaseCode Tools Fonts ProgramStep ProgramPixels ProgramFat ProgramDir ProgramPath ProgramList ProgramOnce ProgramTree ProgramDrive ProgramSwap ProgramHex ProgramSha256sum ProgramCmp ProgramDu ProgramHelp ProgramParse ProgramGlob ProgramBrain ProgramShell ProgramCall ProgramShow NextNames"; for t in $MORE; do names+=" More${t^}"; done; for f in spec/*.lean proofs/*.lean; do n=$(basename "$f" .lean); put "$n.lean" < "$f"; names+=" $n"; done
{ echo "all: $(printf '%s.olean ' $names)"; for n in $names; do echo "$n.olean: $n.lean one.sh $(sed -n 's/^import //p' "$O/$n.lean" | sed 's/$/.olean/' | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$n"; done; } | put Makefile
put one.sh < one.sh
make -s -C "$O" -j4
python3 nano/next/proofs.py "$O/next"; make -s -C "$O/next" -j4      # the machine code of the next base: the same proofs with its places, and a disk is asked for again before each read
