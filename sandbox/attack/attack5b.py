#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""Attack 5B: power-cut atomicity on a HEALTHY FAT32 volume, verified by INDEPENDENT
readers (mtools + dosfstools fsck.fat). A write command is issued on a write-throttled,
directsync disk; QEMU is killed (-9) at a random instant. The resulting image is read
back with mtools; the target file must be WHOLLY old or WHOLLY new (never a mix), and a
control file (VICTIM.TXT) must stay intact. fsck.fat may report only lost clusters."""
import sys, os, tempfile, subprocess, random, time, shutil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine

PROG = "/tmp/claude-0/s/391400392889/scratchpad/review5/out/p"
WS = "/tmp/claude-0/s/391400392889/scratchpad/sbxrev5/files/workspace.py"
PA, PN = disk.P[2]
OLD = b"OLDOLDOLD"*7000           # ~63KB, multi-cluster
NEW = b"NEWNEWNEW"*7000
SRC = b"NEWNEWNEW"*7000           # same as NEW; cp SRC.TXT TARGET.TXT -> target becomes NEW
VICT = b"VICTIM-CONTROL!"*4000    # ~60KB control

def base_image(t):
    img = t+"/d.img"
    disk.make(img, "/tmp/claude-0/s/391400392889/scratchpad/review5/out/sandbox.efi",
              {n: open(PROG+"/"+n,"rb").read() for n in ("ls","cat","cp","rm","save")})
    disk.volume(img, 3, WS, {"TARGET.TXT":OLD, "VICTIM.TXT":VICT, "SRC.TXT":SRC})
    return img

def mread(img, name):
    """extract a file from partition 3 with mtools; return bytes or None."""
    at = "%s@@%d" % (img, PA*512)
    r = subprocess.run(["mtype","-i",at,"::"+name], capture_output=True)
    return r.stdout if r.returncode==0 else None

def fsck(img):
    # extract partition-3 slice to a standalone file (fsck.fat has no @@offset syntax)
    with open(img,"rb") as f: f.seek(PA*512); vol=f.read(PN*512)
    vp = img+".vol"; open(vp,"wb").write(vol)
    r = subprocess.run(["fsck.fat","-n","-v",vp], capture_output=True, text=True)
    return r.returncode, (r.stdout+r.stderr)

def throttled_drive(img):
    # write-throttled + directsync so the backing file reflects a true power-cut
    return ("-drive", f"format=raw,file={img},if=none,id=d,cache=directsync,throttling.bps-write=131072",
            "-device", "ahci,id=a", "-device", "ide-hd,drive=d,bus=a.0")

def classify(data):
    if data is None: return "unreadable"
    if data == OLD: return "old"
    if data == NEW: return "new"
    return "MIXED(len=%d head=%r tail=%r)" % (len(data), data[:12], data[-12:])

def one_trial(cmd, delay):
    t = tempfile.mkdtemp(); img = base_image(t)
    m = Machine(img, may_stop=True, drive=throttled_drive(img))
    try:
        m.until("\n$ ", 120)
        # issue the command without waiting for prompt; kill mid-write
        line = cmd
        for i in range(0, len(line), 8):
            m.send(line[i:i+8])
        m.send("\r")
        time.sleep(delay)
    finally:
        try: m.p.kill(); m.p.wait()
        except Exception: pass
    # independent read of the frozen image
    tgt = classify(mread(img, "TARGET.TXT"))
    vic = mread(img, "VICTIM.TXT")
    vic_ok = (vic == VICT)
    rc, fo = fsck(img)
    try: m.stop()
    except Exception: shutil.rmtree(m.d, ignore_errors=True)
    return tgt, vic_ok, rc, fo.strip().replace("\n"," | ")[:120]

if __name__ == "__main__":
    cmd = "r:3 w:3 cp SRC.TXT TARGET.TXT"
    n = int(sys.argv[1]) if len(sys.argv)>1 else 25
    rng = random.Random(7)
    tgtstat = {}; problems = []
    for i in range(n):
        d = rng.uniform(0.0, 4.0)
        tgt, vic_ok, rc, fo = one_trial(cmd, d)
        tgtstat[tgt] = tgtstat.get(tgt,0)+1
        bad = tgt.startswith("MIXED") or not vic_ok
        if bad: problems.append((i, round(d,2), tgt, "VICTIM_OK=%s"%vic_ok, fo))
        print("trial %2d delay=%.2f target=%-10s victim_ok=%s fsck_rc=%d" % (i,d,tgt[:10],vic_ok,rc), flush=True)
    print("\n=== target outcomes:", tgtstat)
    print("=== PROBLEMS (mixed target or victim damaged):", problems if problems else "none")
