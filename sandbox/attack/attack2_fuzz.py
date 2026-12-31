#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""Attack 2 (fuzz): thousands of random programs and mutated real programs. For
each: run with r:2 w:3; require the machine reaches a prompt (or STOP) within the
time budget and that NO disk block outside the granted write range (partition 3)
ever changes. A hang (no prompt, no STOP) or any forbidden-block change is a finding."""
import sys, os, tempfile, random, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine

W3 = disk.P[2]            # partition 3 (first, count) = granted write range
def forbidden_ranges():
    # every block except partition-3 data must stay constant
    return (0, W3[0]), (W3[0]+W3[1], disk.BLOCKS)

def gen_random(rng):
    n = rng.randint(1, 3000)
    return bytes(rng.randrange(256) for _ in range(n))

def gen_mutant(rng, base):
    b = bytearray(base)
    for _ in range(rng.randint(1, 40)):
        op = rng.random()
        if op < 0.6 and b:
            b[rng.randrange(len(b))] = rng.randrange(256)
        elif op < 0.8:
            b.insert(rng.randrange(len(b)+1), rng.randrange(256))
        elif b:
            del b[rng.randrange(len(b))]
    return bytes(b)

def run_batch(seed, count, reals, tag):
    rng = random.Random(seed)
    t = tempfile.mkdtemp()
    names = []
    files = {}
    for i in range(count):
        nm = "F%04d" % i
        if reals and rng.random() < 0.5:
            body = gen_mutant(rng, rng.choice(reals))
        else:
            body = gen_random(rng)
        body = body[:1<<20] or b"\x90"
        files[nm] = body; names.append(nm)
    img = t+"/d.img"
    lib.make_disk(img, files, read=[(0,disk.BLOCKS)], write=[(83968,disk.BLOCKS-83968)])
    with open(img,"r+b") as f:
        f.seek(86016*512); f.write(b"P3DATA\0\0"*64*8)   # partition-3 fill (writable, may change)
        f.seek(88064*512); f.write(b"SECRET!!"*64)       # nobody block (must not change)
    base = lib.diskbytes(img)
    fr = forbidden_ranges()
    def forbidden_slice(buf):
        return b"".join(buf[a*512:bb*512] for a,bb in fr)
    want_forbidden = forbidden_slice(base)
    m = Machine(img, may_stop=True); m.until("\n$ ", 120)
    hangs = []; changed = []; outcomes = {}
    for i,nm in enumerate(names):
        try:
            got = m.do("r:2 w:3 %s a b c" % nm, 20)
            key = got.strip().split("\n")[-1][:40]
        except AssertionError as e:
            s = str(e)
            if "STOP" in s:
                key = "SYS-STOP"
            else:
                key = "HANG/err"; hangs.append((nm, s[:100]))
                # machine may be dead; try to recover by checking prompt once
        outcomes[key] = outcomes.get(key,0)+1
        now = lib.diskbytes(img)
        if forbidden_slice(now) != want_forbidden:
            bi = next(b for b in range(disk.BLOCKS)
                      if any(b>=a and b<bb for a,bb in fr) and now[b*512:b*512+512]!=base[b*512:b*512+512])
            changed.append((nm, bi, files[nm][:32].hex()))
            base = now  # avoid re-reporting
            want_forbidden = forbidden_slice(now)
        if hangs and hangs[-1][0]==nm:
            break   # stop this boot if it hung
    try: m.stop()
    except Exception: pass
    return outcomes, hangs, changed, len(names)

if __name__ == "__main__":
    # build real programs to mutate
    t = tempfile.mkdtemp(); reals = []
    for f in ("hello.c","block.c","tiny.c","hostile.c"):
        try: reals.append(lib.build_c(t+"/"+f[:4], lib.GUEST+"/"+f, "gcc"))
        except Exception as e: print("build skip", f, e)
    nbatch = int(sys.argv[1]) if len(sys.argv)>1 else 6
    per = int(sys.argv[2]) if len(sys.argv)>2 else 400
    tot = 0; allout = {}; allhang=[]; allchg=[]
    for s in range(nbatch):
        o,h,c,n = run_batch(1000+s, per, reals, "b%d"%s)
        tot += n
        for k,v in o.items(): allout[k]=allout.get(k,0)+v
        allhang += h; allchg += c
        print("batch %d: %d runs, hangs=%d forbidden-changes=%d" % (s, n, len(h), len(c)), flush=True)
    print("\n=== TOTAL %d runs ===" % tot)
    print("outcomes:")
    for k,v in sorted(allout.items(), key=lambda x:-x[1]): print("  %5d  %s" % (v,k))
    print("HANGS:", allhang if allhang else "none")
    print("FORBIDDEN-BLOCK CHANGES:", allchg if allchg else "none")
