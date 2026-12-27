"""prove.py SEED N: per program, a proof by Lean's kernel that the text the stage makes computes Lean's own `m`.  Runs the named cases,
combo.py's texts and N random programs (half dense, half large) through $OUT/flat (build.sh) and every accepted one through oracle.py.
ORACLE: the folder Testing/trialexport of keep_round1_trialexport, after `lake build Oracle` there; lean on PATH.
Exit 1 on `different`, `wrong_accept` or `tool_bug`; the other verdicts are printed."""
import collections, os, random, shutil, sys
from multiprocessing import Pool
import chk, combo, fuzz
from cases import ACCEPT
sys.path.insert(0, os.environ["ORACLE"]); from oracle import check
if __name__ == "__main__":
    s0, N = int(sys.argv[1]), int(sys.argv[2]); W = f"{chk.S}/pv{s0}"; shutil.rmtree(W, ignore_errors=True)
    src = [(f"a{i}", c[1]) for i, c in enumerate(ACCEPT)] + [(n, t) for _, n, t in combo.C] + [(f"f{i}", fuzz.small(s0 + i) if i % 2 else fuzz.prog(s0 + i)) for i in range(N)]
    for j in range(4): os.makedirs(f"{W}/{j}")
    for k, (n, t) in enumerate(src): open(f"{W}/{k % 4}/{n}.src", "w").write(t)
    with Pool(4) as p: vs = p.map(chk.nano, [f"{W}/{j}" for j in range(4)])
    L = [(n, f"{W}/{j}/{n}.src", f"{W}/{j}/{n}.low") for j, d in enumerate(vs) for n, v in d.items() if v == "ACCEPT"]
    env = os.environ.pop("LEAN_PATH", None); R = check(L); assert R, "nothing was accepted"
    print(len(src), "programs,", len(L), "accepted:", dict(collections.Counter((x["id"][0] + " " + x["verdict"]) for x in R)))
    for x in R:
        if x["verdict"] != "proved": print(x["verdict"], x["id"], x["detail"][:300], "\n   ", next(t for n, t in src if n == x["id"]).replace(fuzz.D, "").strip()[:400])
    sys.exit(any(x["verdict"] in ("different", "wrong_accept", "tool_bug") for x in R))
