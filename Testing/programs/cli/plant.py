#!/usr/bin/env python3
"""plant.py [N] [TOOL ..]: is the fuzzer awake? Every line of plants.txt is a mistake: TOOL | FILE | the text | the wrong text (the text must stand in FILE exactly once).
Each is planted in a copy of this directory, compiled, and `fuzz.py` with N inputs (800) must find it; a mistake that is not found is an error here. A FILE in proofs/ is a specification: `fuzz.py --spec` must find it. Then the same with the right ones: no difference. UNPROVEN test glue."""
import multiprocessing, os, shutil, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); A = sys.argv[1:]; N = A.pop(0) if A and A[0].isdigit() else "800"
P = [l.rstrip("\n").split(" | ") for l in open(f"{H}/plants.txt") if l.strip() and l[0] != "#"]; assert all(len(p) == 4 for p in P)
P = [p for p in P if not A or p[0] in A]; assert P
def one(p):
    tool, file, old, new = p
    with tempfile.TemporaryDirectory(dir=H + "/..") as d:  # beside this directory: the scripts look for the compiler by a relative path
        for k in ("lib", "tools", "unproved", "proofs"): shutil.copytree(f"{H}/{k}", f"{d}/{k}")
        for k in ("build.sh", "fuzz.py", "prove.sh", "cli_x86.c", "awk_corners.txt"): shutil.copy(f"{H}/{k}", d)
        if old:
            t = open(f"{d}/{file}").read(); assert t.count(old) == 1, (p, t.count(old)); open(f"{d}/{file}", "w").write(t.replace(old, new))
        if file[:7] == "proofs/":
            r = subprocess.Popen([f"{d}/fuzz.py", "--spec", N, "1", tool], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
            try: r.stdout, r.stderr = r.communicate(timeout=1200)
            except subprocess.TimeoutExpired: os.killpg(r.pid, 9); r.wait(); return True  # the wrong specification runs for ever: that is noticed
            assert r.returncode in (0, 1) and ("DIFFERENT" in r.stdout) == r.returncode, (p, r.stdout, r.stderr); return r.returncode == 1
        b = subprocess.run([f"{d}/build.sh", f"{d}/out", tool], capture_output=True, text=True); assert b.returncode == 0, (p, b.stdout, b.stderr)
        r = subprocess.run([f"{d}/fuzz.py", f"{d}/out", N, "1", tool], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr
        found = "DIFFERENT" in r.stdout or f"/out/{tool}', " in r.stderr and "TimeoutExpired" in r.stderr; assert found or r.returncode == 0, (r.stdout, r.stderr); return found
if __name__ == "__main__":
    P += [[t, f, "", ""] for t, f in sorted({(p[0], "proofs/" * (p[1][:7] == "proofs/")) for p in P})]; bad = 0
    with multiprocessing.Pool(os.cpu_count()) as pool:
        for p, found in zip(P, pool.imap(one, P)):
            ok = found == bool(p[2]); bad += not ok; print(("ok       " if ok else "NOT OK   ") + (f"{p[0]}: `{p[2]}` -> `{p[3]}` " if p[2] else f"{p[0]} {p[1]} as it is ") + ("found" if found else "no difference"), flush=True)
    sys.exit(bad > 0)
