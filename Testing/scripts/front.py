#!/usr/bin/env python3
"""front.py NANORUN B2 DIR... : does nano's verdict on a program change when UNRELATED declarations stand in front of it?  It must not.  UNPROVEN test glue.
B2: a B2.bin or a commit.  DIR: as for accept_cmp.py; EVERY=k: every k-th program; ONLY="buf word": these declarations.  The declarations (FRONT) make the stages write their own defs and types in front (`@`, `@b`, `@:T`, `Option`, `Bool`), or are identity functions as these are.
A rule that knows something by its place is switched off by them: `NumSpec.openP` once looked at def 0 only, and a structure with a `Buf` field made nano accept programs that Lean refuses (93cbab04).
GAINED: refused alone, accepted with a declaration; Lean is asked about the program alone, and WRONG means it refuses it.  LOST: the other way round.  Exit 1 for every GAINED, and for a LOST that front_lost.txt does not explain."""
import collections, os, re, subprocess, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from accept_cmp import H, T, collect, comp, ok
FRONT = {
 "asc": "def zqa (a : UInt64) : UInt64 := let v : UInt64 := a; v\n",
 "word": "structure Zqw where\n  zqx : UInt64\n  zqy : UInt64\ndef zqw (u : UInt64) : Zqw := let q : Zqw := ⟨u, 1⟩; q\n",
 "buf": "structure Zqb where\n  zqc : Buf\n  zqn : UInt64\ndef zqb (u : UInt64) (c : Buf) : Zqb := let q : Zqb := ⟨c, u⟩; q\n",
 "enum": "inductive Zqe where\n  | zqr | zqg\nderiving DecidableEq\ndef zqe (c d : Zqe) : Zqe := let q : Zqe := match c with | .zqr => d | .zqg => .zqr; if q == d then c else d\n",
 "sum": "inductive Zqs where\n  | zqv (zqu : UInt64) | zqz\ndef zqs (s : Zqs) : Zqs := let q : Zqs := match s with | .zqv u => .zqz | .zqz => .zqv 3; q\n",
 "option": "def zqo (o : Option UInt64) : Option UInt64 := let q : Option UInt64 := match o with | none => some 3 | some x => none; q\n",
 "id": "def zqi (a : UInt64) : UInt64 := a\ndef zqn (a : Nat) : Nat := a\ndef zqj (a : UInt64) : UInt64 := let v := zqi (let s := a + 1; s); v\n"}
FRONT["buf+option"] = FRONT["buf"] + FRONT["option"]; FRONT["sum+enum"] = FRONT["sum"] + FRONT["enum"]
if os.environ.get("ONLY"): FRONT = {n: FRONT[n] for n in os.environ["ONLY"].split()}
def job(f):
    b = open(f, "rb").read(); r = [ok(NR, B2, f)]
    for d in FRONT.values():
        p = f"{T}/p{os.getpid()}"; open(p, "wb").write(d.encode() + b); r.append(ok(NR, B2, p))
    return r
def lean(f):
    p = f"{T}/l{os.getpid()}.lean"; open(p, "wb").write(open(H + "/../../Nano/Main/Prelude.lean", "rb").read() + open(f, "rb").read()); r = subprocess.run(["lean", p], capture_output=True, text=True); return r.returncode == 0 and "error" not in r.stdout
if __name__ == "__main__":
    NR = os.path.abspath(sys.argv[1]); B2 = comp(sys.argv[2], "b2"); every = int(os.environ.get("EVERY", 1)); L = [f for f in collect(sys.argv[3:]) if re.match(rb"\s*(def|structure|inductive)\b", open(f, "rb").read())][::every]
    for n, d in FRONT.items(): p = f"{T}/f"; open(p, "w").write(d + "def m (x : List UInt8) : List UInt8 := put [] 1\n"); assert ok(NR, B2, p), f"the declaration {n} is refused by itself"; assert lean(p), n
    with Pool(int(os.environ.get("J", 4))) as p:
        R = p.map(job, L, chunksize=8); gain = [i for i, r in enumerate(R) if not r[0] and any(r)]; ln = dict(zip(gain, p.map(lean, [L[i] for i in gain], chunksize=1)))
    why = [l.split(" | ", 1) for l in open(H + "/front_lost.txt").read().splitlines() if l and l[0] != "#"]; c = collections.Counter(); bad = 0; shown = collections.Counter()
    for i, r in enumerate(R):
        w = [n for n, v in zip(FRONT, r[1:]) if v != r[0]]
        if not w: continue
        k = "LOST" if r[0] else "GAINED" if ln[i] else "GAINED, WRONG"; e = next((y for x, y in why if re.search(x, open(L[i], encoding="utf-8", errors="replace").read())), None) if r[0] else None
        if e: c[f"lost, known: {e}"] += 1; continue
        bad += 1; c[k] += 1; shown[k] += 1
        if shown[k] <= int(os.environ.get("SHOW", 12)): print(k, L[i], w)
    for k, n in c.items(): print(f"  {n} {k}")
    print(f"front: {len(L)} programs, {sum(r[0] for r in R)} accepted alone, {len(FRONT)} declarations in front of each; {bad} with another verdict"); sys.exit(1 if bad else 0)
