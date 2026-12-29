"""cm.py SEED SECONDS: break one check of the compiler's own source at a time; do the attack programs notice?"""
import json, os, random, re, subprocess, sys, time
seed, secs = int(sys.argv[1]), float(sys.argv[2]); R = random.Random(seed); D = f"cm/{seed}"; os.makedirs(D, exist_ok=True)
SRC = open("../v2self/self_S_input.txt").read(); POOL = json.load(open("pool.json")); GOOD = [bytes.fromhex(x) for x in json.load(open("good.json"))]
def run(b, t, to=1): 
    try: r = subprocess.run(["./shim", b], input=t, capture_output=True, timeout=to); return r.stdout if r.returncode == 0 else b""
    except subprocess.TimeoutExpired: return b"T"
C = [m for m in re.finditer(r"if ((?:\([^()]*\)|[a-z0-9]+(?: (?:\([^()]*\)|[a-z0-9]+))*?)) (==|<|≤|!=) ((?:\([^()]*\)|[a-z0-9]+)(?: (?:\([^()]*\)|[a-z0-9]+))*) then", SRC)]
import hashlib
H = lambda c: hashlib.md5(c).digest()[:6]; ENV = dict(os.environ, LEAN_PATH=".")
def lean(t, k):
    f = f"{D}/{k}.lean"; open(f, "w").write("import Pre\n" + t + "\n#eval [[], [0, 0], [1, 2, 3], [200, 7, 255, 0, 9], [5, 5, 5, 5, 5, 5]].map m\n")
    try: r = subprocess.run(["lean", "-j1", f], capture_output=True, text=True, timeout=20, env=ENV)
    except subprocess.TimeoutExpired: return None
    if ": error" in r.stdout or r.returncode: return "refuses"
    v = re.findall(r"^\[\[.*\]\]$", r.stdout.replace("\n ", " "), re.M); return json.loads(v[-1]) if v else None
def value(c):
    o = []; open(f"{D}/c", "wb").write(c)
    for i in ([], [0, 0], [1, 2, 3], [200, 7, 255, 0, 9], [5] * 6):
        open(f"{D}/i", "wb").write(bytes(i)); open(f"{D}/o", "wb").close(); subprocess.run(["./nanorun", f"{D}/c", f"{D}/i", f"{D}/o", "1024"], capture_output=True, timeout=20); o.append(list(open(f"{D}/o", "rb").read()))
    return o
T = time.time()
while time.time() - T < secs:
    m = R.choice(C); a, op, b = m.groups(); w = R.choice(["true", "false"]); new = f"if {a} {'==' if w == 'true' else '<'} {a} then"
    d = re.findall(r"(?m)^def ([A-Za-z0-9_']+)", SRC[:m.start()])[-1]; out = dict(d=d, line=SRC.count("\n", 0, m.start()) + 1, was=m[0], now=w)
    rv = run("cur.x86", (SRC[:m.start()] + new + SRC[m.end():]).encode(), 5)
    if len(rv) < 1000: out["r"] = "does not compile"; print(json.dumps(out), flush=True); continue
    x = run("jxself.x86", rv, 10); open(f"{D}/k.x86", "wb").write(x); ordinary = 0; newly = []; bad = None
    for k, (t, g) in enumerate(zip(POOL, GOOD)):
        c = run(f"{D}/k.x86", t.encode())
        if g and (not c or H(c) != g): ordinary += 1
        if not g and c: newly.append((k, c))
        if ordinary >= 3 and len(newly) == 0 and k > 300: break
        if len(newly) in (1, 4, 9, 16) and newly[-1][0] == k and c != b"T":
            l = lean(t, k)
            if l == "refuses" or (l and value(c) != l): bad = (k, "wrong accept" if l == "refuses" else "wrong value"); break
    if not bad:
        for k, c in newly[:12]:
            l = lean(POOL[k], k)
            if c != b"T" and (l == "refuses" or (l and value(c) != l)): bad = (k, "wrong accept" if l == "refuses" else "wrong value"); break
    out.update(r=bad[1] if bad else "ordinary programs break" if ordinary else "only more accepted" if newly else "UNNOTICED", pool=bad and bad[0], n=len(newly)); print(json.dumps(out), flush=True)
