#!/usr/bin/env bash
# run.sh WORK: the count of Testing/notes/TARGETS_SVG.md, about 6 minutes.  WORK is a new folder.  Needs network (lean-svg) and the branch keep_round1_targets (dump.lean, classify.py).
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); mkdir "$1"; export W; W=$(cd "$1" && pwd); T=origin/keep_round1_targets:Testing/targets
for f in dump.lean classify.py; do git -C "$D" show "$T/$f" > "$W/$f"; done; cp "$D/base.py" "$W/"
GIT_LFS_SKIP_SMUDGE=1 git clone -q https://github.com/rowancallahan/lean-svg "$W/src"; git -C "$W/src" checkout -q df8e6638b3b06f3bdfaa77cb220594da2d99031c; cp -r "$W/src" "$W/svg"; cp "$D/../../lean-toolchain" "$W/svg/"
cd "$W/svg"; cc -c -O2 -fPIC -fno-stack-protector -U_FORTIFY_SOURCE -I "$(lean --print-prefix)/include" "$D/hook.c" -o hook.o
python3 - <<'P'
import glob, os, re
for f in glob.glob("LeanSvg/Fonts/*.lean"):                    # the fonts are 31 MB of text: each long text is cut short, no plain picture needs them
    t = open(f).read(); open(f, "w").write(re.sub(r'"[^"\n]{60,}"', '"AAAA"', t))
def rep(t, a, b): assert t.count(a) == 1, a; return t.replace(a, b)
w = "".join(f',"-Wl,--wrap=lean_{x}"' for x in "nat_big_add nat_big_mul nat_shiftl nat_pow int_big_add int_big_sub int_big_mul nat_overflow_mul".split())
t = rep(open("lakefile.toml").read(), 'version = "0.1.0"\n', 'version = "0.1.0"\nmoreLeancArgs = ["-finstrument-functions","-O1"]\n'); a = 'name = "lean-svg"\nroot = "Main"\n'
open("lakefile.toml", "w").write(rep(t, a, a + f'moreLinkArgs = ["hook.o"{w}]\n'))
# dump.lean with the order in which a definition needs things, and the types of the operators
t = open(os.environ["W"] + "/dump.lean").read(); t = rep(t, "  calls : NameSet := {}\n", "  ord : Array String := #[]\n  calls : NameSet := {}\n")
t = rep(t, "modify fun st => { st with f := st.f.insert s (st.f.getD s 0 + 1) }", "modify fun st => { st with ord := if st.f.contains s then st.ord else st.ord.push s, f := st.f.insert s (st.f.getD s 0 + 1) }")
ops = ", ".join("``" + x for x in "HAdd.hAdd HSub.hSub HMul.hMul HDiv.hDiv HMod.hMod HPow.hPow HShiftLeft.hShiftLeft HShiftRight.hShiftRight HAnd.hAnd HOr.hOr HXor.hXor Min.min Max.max Neg.neg".split())
t = rep(t, "        -- arithmetic on Nat/Int\n", f"        if [{ops}].contains c then\n          match ← whnfR args[0]! with | .const k _ => feat s!\"ar:{{k}}:{{c}}\" | _ => pure ()\n")
open(os.environ["W"] + "/dump2.lean", "w").write(rep(t, '("calls", toJson', '("ord", toJson s.ord), ("calls", toJson'))
P
lake build lean-svg > "$W/build.log"; OUT=$W/svg2.jsonl lake env lean "$W/dump2.lean"; lake env lean "$D/stems.lean"; mkdir "$W/h"; B=.lake/build/bin/lean-svg
! HOOK=$W/h/BASE.hk $B
for p in 01_triangle 02_rect_circle 03_curves 05_transform 06_evenodd 09_viewbox 104_root_background 19_sierpinski; do HOOK=$W/h/$p.hk $B tests/svg/$p.svg "$W/h/$p.png"; done
python3 "$D/table.py"; python3 "$D/today.py"
