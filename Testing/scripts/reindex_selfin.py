#!/usr/bin/env python3
"""reindex_selfin.py OLD_INPUT NEW_INPUT FILE... : re-number C's def indices in hand-written proofs over Cert.PC
(Nano/Tests/SelfInPath.lean, SelfInQuiet.lean) after a change that adds, removes or moves defs of C's source.

Def j of C is the j-th `def` of self_S_input.txt (= Cert.PC.d<j>). Each index in FILE is read against OLD_INPUT (the
self_S_input.txt the file was written for), mapped to its def NAME, and replaced by that name's index in NEW_INPUT.
Index positions rewritten: PC.d/b/z/s<j>, ok_<j>, `F inp <j>`, `good <j>`, `quiet inp <j>`, `ms[<j>]?`, `cal <i> <j>`,
`Pre inp <j>`, `pre_length inp <j>`. A name missing from NEW_INPUT (a removed def) is an error: that proof needs a hand edit.
Lemma labels (`X181`, `g13`, `h181`) are names, not indices: left alone. SelfInQuiet's `S` is generated: recompute it
with its own generator, not with this script."""
import re, subprocess, sys


def names(path):
    if ':' in path and not path.startswith('/'):   # COMMIT:PATH
        txt = subprocess.run(['git', 'show', path], capture_output=True, text=True, check=True).stdout
    else:
        txt = open(path).read()
    ns = re.findall(r"^def ([A-Za-z_0-9']+)", txt, re.M)
    assert len(ns) == len(set(ns)), "duplicate def names"
    return ns


old, new = names(sys.argv[1]), names(sys.argv[2])
nidx = {n: j for j, n in enumerate(new)}
moved = 0


def m(j):
    global moved
    j = int(j)
    if j == len(old):   # a prefix length (`Pre inp j`, `good j`) may be the whole program
        moved += len(new) != j
        return str(len(new))
    assert j < len(old), f"index {j} out of range of {sys.argv[1]}"
    n = old[j]
    assert n in nidx, f"def {j} ({n}) is not in {sys.argv[2]}: hand edit needed"
    moved += nidx[n] != j
    return str(nidx[n])


PAT = [
    (r"\bPC\.([dbzs])(\d+)\b", lambda g: f"PC.{g[1]}{m(g[2])}"),
    (r"\bok_(\d+)\b", lambda g: f"ok_{m(g[1])}"),
    (r"\bF (\[\]|inp) (\d+)\b", lambda g: f"F {g[1]} {m(g[2])}"),
    (r"\bPre (\[\]|inp) (\d+)\b", lambda g: f"Pre {g[1]} {m(g[2])}"),
    (r"\bpre_length (\[\]|inp) (\d+)\b", lambda g: f"pre_length {g[1]} {m(g[2])}"),
    (r"\bgood (\d+)\b", lambda g: f"good {m(g[1])}"),
    (r"\bquiet (\[\]|inp) (\d+)\b", lambda g: f"quiet {g[1]} {m(g[2])}"),
    (r"\bms\[(\d+)\]\?", lambda g: f"ms[{m(g[1])}]?"),
    (r"\bcal (\d+) (\d+)\b", lambda g: f"cal {m(g[1])} {m(g[2])}"),
]
for f in sys.argv[3:]:
    s = open(f).read()
    for p, r in PAT:
        s = re.sub(p, lambda mo: r((mo.group(0),) + mo.groups()), s)
    open(f, 'w').write(s)
print(f"reindex_selfin: {len(old)} -> {len(new)} defs, {moved} index occurrences moved")
