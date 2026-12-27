#!/usr/bin/env python3
"""grid.py CHECK DIR : a let whose value is a block, in every combination of scrutinee x form x place x use.  Accepted by the rule => Lean accepts.  Exit 1 on a wrong accept.
A FEATURE THAT ADDS SYNTAX ADDS A ROW HERE: a new operator or comparison to S and U, a new block or binding to M and P.  The hole of 2026-12 (typed let + match on `b + 1` + `<`)
was open because the typed let came after the random tests were made, and none of them put a match in one."""
import collections, os, re, subprocess, sys
from multiprocessing import Pool
S = {"var": "b", "b+1": "b + 1", "1+b": "1 + b", "a+b+1": "a + b + 1", "b-3": "b - 3", "b&&&1": "b &&& 1", "b/0": "b / 0", "(b+1)": "(b + 1)", "b+a": "b + a", "h b": "h b", "h 3": "h 3",
     "h (b+1)": "h (b + 1)", "3": "3", "b>>>1": "(b >>> 1)", "if-3": "(if a < b then 3 else b)", "if-var": "(if a < b then a else b)", "if-cond": "(if a < 5 then a else b)",
     "-b": "-b", "-b+1": "-b + 1", "-(b+1)": "-(b + 1)", "-3": "-3", "~b+1": "~~~b + 1", "max": "max b 1"}
M = {"match": "match {s} with | 1 => b | _ => a", "numarms": "match {s} with | 1 => 3 - 5 | _ => a", "match2": "match {s}, a with | 1, 2 => b | _, _ => a", "or": "match {s} with | 1 | 2 => b | _ => a",
     "bind": "match {s} with | 1 => b | q => q", "nested": "match b with | 0 => a | _ => (match {s} with | 1 => b | _ => a)", "inner": "let z := {s}; match z with | 1 => b | _ => a",
     "innertyped": "let z : UInt64 := {s}; match z with | 1 => b | _ => a", "innermatch": "let z := a; match {s} with | 1 => b | _ => z", "hidden": "let z : UInt64 := (match {s} with | 1 => b | _ => a); z",
     "let": "let y := {s}; if 1 == y then b else a", "let2": "let y := {s}; y", "if": "if {s} == 1 then b else a", "iflt": "if {s} < 7 then b else a"}
P = {"typed": "let v : UInt64 := {m}; {u}", "paren": "let v : UInt64 := ({m}); {u}", "have": "have v : UInt64 := {m}; {u}", "untyped": "let v := ({m}); {u}", "arg": "let v := h ({m}); {u}",
     "typedarg": "let v : UInt64 := h ({m}); {u}", "operand": "let v := a + h ({m}); {u}", "tuple": "let (v, w) := (h ({m}), a); {u}", "branch": "let v : UInt64 := if a < b then a else ({m}); {u}",
     "chain": "let k : UInt64 := {m}; let v := k; {u}", "chaintyped": "let k : UInt64 := {m}; let v : UInt64 := k; {u}", "aftertuple": "let (p, q) := (h a, a); let v : UInt64 := {m}; {u}",
     "beforetuple": "let v : UInt64 := {m}; let (p, q) := (h a, a); {u}", "way out": "let s : UInt64 := {s}; let v : UInt64 := {m1}; {u}",
     "zero arm": "match n with | 0 => let v : UInt64 := {m}; {u} | k + 1 => l k b a", "step arm": "match n with | 0 => b | k + 1 => let v : UInt64 := {m}; l k v ({u})", "whole arm": "match n with | 0 => {m} | k + 1 => l k ({m}) ({u1})"}
LOOP = ("zero arm", "step arm", "whole arm")   # a match on the def's own counter: a loop `l`, which `g` calls
U = {"1<v": "if 1 < v then 9 else b", "v<1": "if v < 1 then 9 else b", "v<a": "if v < a then 9 else b", "1>v": "if 1 > v then 9 else b", "v<=1": "if v <= 1 then 9 else b", "v>=a": "if v >= a then 9 else b",
     "v==1": "if v == 1 then 9 else b", "v!=1": "if v != 1 then 9 else b", "&&": "if v < 1 && 1 < a then 9 else b", "v+1": "v + 1", "v+1<a": "if v + 1 < a then 9 else b", "shift": "v >>> 1",
     "match": "match v with | 0 => 9 | _ => b", "match-": "match v - 1 with | 0 => 9 | _ => b", "unused": "a", "arg": "h (if v < 3 then 1 else 2)", "v": "v",
     "1=v": "if 1 = v then 9 else b", "v≠1": "if v ≠ 1 then 9 else b", "v≤1": "if v ≤ 1 then 9 else b", "1≥v": "if 1 ≥ v then 9 else b", "v=a": "if v = a then 9 else b", "∧": "if v = 1 ∧ a < v then 9 else b", "¬": "if ¬ v < 1 then 9 else b"}
NAT = os.environ.get("NAT") == "1"   # NAT=1: all of `g` over Nat, for a CHECK that knows Nat; no bit operators
if NAT: S = {k: s for k, s in S.items() if not re.search(r"&|>>>|~|^-|\(-", s)}; U = {k: u for k, u in U.items() if ">>>" not in u}; P = {k: p for k, p in P.items() if k not in LOOP}
H = "def h (a : UInt64) : UInt64 := a * 3 + 1\n"; K = 1000
if NAT: H = H.replace("UInt64", "Nat")
EVERY = int(os.environ.get("EVERY", "1"))   # every k-th program only
IT = [(s, m, p, u) for s in S for m in M for p in P for u in U][::EVERY]
def text(i, g):
    s, m, p, u = IT[i]; t = P[p].format(m=M[m].format(s=S[s]), m1=M[m].format(s="s"), s=S[s], u=U[u], u1=re.sub(r"\bv\b", "a", U[u])) + "\n"; l = "l" + g[1:]
    t = f"def {l} (n : Nat) (a b : UInt64) : UInt64 := {re.sub(chr(92) + 'bl k', l + ' k', t)}def {g} (a b : UInt64) : UInt64 := {l} 2 a b\n" if p in LOOP else f"def {g} (a b : UInt64) : UInt64 := " + t
    return t.replace("UInt64", "Nat") if NAT else t
def job(z):
    C, D, k = z; I = range(k, min(k + K, len(IT))); f = f"{D}/{k}"; open(f + ".lean", "w").write(H + "".join(text(i, f"g{i}") for i in I))
    r = subprocess.run(["lean", "-DmaxErrors=1000000", "-Dlinter.all=false", f + ".lean"], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr
    ln = [i for i in I for _ in range(text(i, 'g').count(chr(10)))]; bad = {ln[int(x) - 2] for x in re.findall(r"\.lean:(\d+):\d+: error", r.stdout)}; assert (r.returncode == 1) == bool(bad)
    for i in I: open(f"{D}/p{i}", "w").write(H + text(i, "g") + "def m (x : List UInt8) : List UInt8 := put [] (" + ("ofN (g (toN (rd x 0)) (toN (rd x 1)))" if NAT else "g (rd x 0) (rd x 1)") + ")\n")
    open(f + ".list", "w").write("".join(f"{D}/p{i}\n" for i in I))
    o = subprocess.run([C, f + ".list"], capture_output=True, text=True, check=True).stdout; assert "PLANT" in os.environ or "CODE DIFFERS" not in o, next(l for l in o.split("\n") if "DIFFERS" in l)
    v = [l.split(" ")[1].strip() for l in o.splitlines()]; assert len(v) == len(I)
    return [(i, i not in bad, x) for i, x in zip(I, v)]
if __name__ == "__main__":
    C, D = map(os.path.abspath, sys.argv[1:3]); os.makedirs(D, exist_ok=True)
    with Pool(int(os.environ.get("JOBS", "4"))) as pool: R = [x for l in pool.map(job, [(C, D, k) for k in range(0, len(IT), K)], chunksize=1) for x in l]
    W = [i for i, lean, v in R if v == "ok" and not lean]
    print(f"{len(R)} programs; Lean accepts {sum(l for _, l, _ in R)}; the rule accepts {sum(v == 'ok' for _, _, v in R)}; wrong accepts {len(W)}; valid ones refused {dict(collections.Counter(v for _, l, v in R if l and v != 'ok'))}")
    for k, n in enumerate(("scrutinee", "form", "place", "use")):
        if W: print(" wrong by", n, dict(collections.Counter(IT[i][k] for i in W)))
    for i in W[:5]: print(text(i, "g"), end="")
    assert sum(v == "ok" for _, _, v in R) > 10000 // EVERY, "the test lost its programs"
    ok = collections.Counter(IT[i][2] for i, _, v in R if v == "ok"); assert all(ok[p] * 10 > len(S) * len(M) * len(U) // EVERY for p in P), f"a place without accepted programs tests nothing: {ok}"
    sys.exit(1 if W else 0)
