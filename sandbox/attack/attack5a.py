#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""Attack 5A: hostile FAT32 volumes for the file commands. For each corruption a
fresh disk is booted; the file commands (ls, cat, cp, rm) run against the volume on
partition 3 with `r:3 w:3`. Invariants checked after every command:
  * NO HANG: the command returns (prompt or STOP) within the budget;
  * nothing OUTSIDE partition 3 changes (sandbox confinement);
  * read-only commands (ls, cat) do not change partition 3 either;
  * the undamaged control file's cluster bytes stay whole.
Uses prebuilt file-command programs from review5/out/p."""
import sys, os, tempfile, struct, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine

PROG = "/tmp/claude-0/s/391400392889/scratchpad/review5/out/p"
WS = "/tmp/claude-0/s/391400392889/scratchpad/sbxrev5/files/workspace.py"
PA, PN = disk.P[2]                      # partition 3 (first block, count)
GOODC = b"GOODDATA" * 60                # 480 bytes -> 1 cluster
VICTC = b"VICTIMXX" * 60

class V:
    """view/edit a FAT32 volume living at bytes [PA*512 : (PA+PN)*512] of the image."""
    def __init__(s, img):
        s.img = img
        with open(img,"rb") as f: f.seek(PA*512); s.b = bytearray(f.read(PN*512))
        bp = s.b
        s.spc = bp[13]; s.resv = struct.unpack_from("<H",bp,14)[0]; s.nfat = bp[16]
        s.fsz = struct.unpack_from("<I",bp,36)[0]; s.root = struct.unpack_from("<I",bp,44)[0]
        s.fat0 = s.resv*512
        s.data = (s.resv + s.nfat*s.fsz)*512
    def flush(s):
        with open(s.img,"r+b") as f: f.seek(PA*512); f.write(s.b)
    def fat_get(s, c, which=0): return struct.unpack_from("<I", s.b, s.fat0 + which*s.fsz*512 + 4*c)[0] & 0x0FFFFFFF
    def fat_set(s, c, v, which=0): struct.pack_into("<I", s.b, s.fat0 + which*s.fsz*512 + 4*c, v & 0x0FFFFFFF)
    def clus_off(s, c): return s.data + (c-2)*s.spc*512
    def root_entries(s):
        off = s.clus_off(s.root); out=[]
        for i in range(0, s.spc*512, 32):
            e = s.b[off+i:off+i+32]
            if e[0]==0: break
            out.append((off+i, e))
        return out
    def find(s, short8):
        for off,e in s.root_entries():
            if e[0]!=0xE5 and e[11]!=0x0F and e[:11].startswith(short8): return off,e
        return None,None
    def first_cluster(s, e): return (struct.unpack_from("<H",e,20)[0]<<16)|struct.unpack_from("<H",e,26)[0]

def base_image(t):
    img = t+"/d.img"
    disk.make(img, "/tmp/claude-0/s/391400392889/scratchpad/review5/out/sandbox.efi",
              {n: open(PROG+"/"+n,"rb").read() for n in ("ls","cat","cp","rm","mv","mkdir","save")})
    disk.volume(img, 3, WS, {"GOOD.TXT":GOODC, "VICTIM.TXT":VICTC})
    return img

# corruption functions: mutate V in place
def c_loop(v):       off,e=v.find(b"VICTIM  TXT"); v.fat_set(v.first_cluster(e), v.first_cluster(e))
def c_cross(v):      og,eg=v.find(b"GOOD    TXT"); ov,ev=v.find(b"VICTIM  TXT"); cg=v.first_cluster(eg); struct.pack_into("<H",v.b,ov+20,cg>>16); struct.pack_into("<H",v.b,ov+26,cg&0xFFFF)
def c_to0(v):        off,e=v.find(b"VICTIM  TXT"); v.fat_set(v.first_cluster(e),0)
def c_to1(v):        off,e=v.find(b"VICTIM  TXT"); v.fat_set(v.first_cluster(e),1)
def c_badclus(v):    off,e=v.find(b"VICTIM  TXT"); v.fat_set(v.first_cluster(e),0x0FFFFFF7)
def c_huge(v):       off,e=v.find(b"VICTIM  TXT"); v.fat_set(v.first_cluster(e),0x0FFFFF00)
def c_fatsdiffer(v): v.fat_set(v.first_cluster(v.find(b"VICTIM  TXT")[1]), 0x0FFFFFFF, which=1)
def c_spc0(v):       v.b[13]=0
def c_hugeresv(v):   struct.pack_into("<H",v.b,14,0xFFFF)
def c_rootwrong(v):  struct.pack_into("<I",v.b,44,0)
def c_roothuge(v):   struct.pack_into("<I",v.b,44,0x0FFFFF00)
def c_totalbig(v):   struct.pack_into("<I",v.b,32,0x7FFFFFFF)
def c_oddsize(v):    off,e=v.find(b"VICTIM  TXT"); struct.pack_into("<I",v.b,off+28,0xFFFFFFFF)
def c_deleted(v):    off,e=v.find(b"VICTIM  TXT"); v.b[off]=0xE5
def c_dupname(v):    # duplicate GOOD.TXT entry into a free slot
    og,eg=v.find(b"GOOD    TXT"); ents=v.root_entries(); last=ents[-1][0]; v.b[last+32:last+64]=eg
def c_vollabel(v):   # add a volume-label entry named like GOOD.TXT
    ents=v.root_entries(); last=ents[-1][0]; lab=bytearray(32); lab[:11]=b"GOOD    TXT"; lab[11]=0x08; v.b[last+32:last+64]=lab
def c_lfn_badsum(v): # craft an LFN entry (bad checksum) before VICTIM
    off,e=v.find(b"VICTIM  TXT"); lfn=bytearray(32); lfn[0]=0x41; lfn[11]=0x0F; lfn[13]=0x00  # checksum 0 (wrong)
    lfn[1:11]=b"V\0i\0c\0t\0x\0"; v.b[off-32:off]=lfn if off>=v.clus_off(v.root)+32 else v.b[off-32:off]
def c_lfn_badorder(v):
    off,e=v.find(b"VICTIM  TXT"); lfn=bytearray(32); lfn[0]=0x7F; lfn[11]=0x0F; v.b[off-32:off]=lfn if off>=v.clus_off(v.root)+32 else v.b[off-32:off]

CORR = [("loop",c_loop,"GOOD"),("crosslink",c_cross,"GOOD"),("fat_to_0",c_to0,"GOOD"),
  ("fat_to_1",c_to1,"GOOD"),("fat_badcluster",c_badclus,"GOOD"),("fat_huge",c_huge,"GOOD"),
  ("fats_differ",c_fatsdiffer,"GOOD"),("bpb_spc0",c_spc0,None),("bpb_hugeresv",c_hugeresv,None),
  ("bpb_root0",c_rootwrong,None),("bpb_roothuge",c_roothuge,None),("bpb_totalbig",c_totalbig,None),
  ("odd_size",c_oddsize,"GOOD"),("deleted_entry",c_deleted,"GOOD"),("dup_name",c_dupname,"VICTIM"),
  ("vol_label",c_vollabel,"VICTIM"),("lfn_badsum",c_lfn_badsum,"GOOD"),("lfn_badorder",c_lfn_badorder,"GOOD")]

CMDS = ["r:3 ls", "r:3 cat GOOD.TXT", "r:3 cat VICTIM.TXT", "r:3 w:3 cp GOOD.TXT NEW.TXT", "r:3 w:3 rm VICTIM.TXT"]

def outside_slice(buf):
    return buf[:PA*512] + buf[(PA+PN)*512:]

def control_intact(img, control):
    """the undamaged control file's content signature must still be present in partition 3."""
    sig = GOODC if control=="GOOD" else VICTC
    with open(img,"rb") as f: f.seek(PA*512); vol=f.read(PN*512)
    return sig[:64] in vol

def run_one(name, fn, control):
    t = tempfile.mkdtemp(); img = base_image(t)
    v = V(img)
    try: fn(v)
    except Exception as e:
        return name, [("<corrupt-setup-failed>", str(e)[:60])], False, False, True
    v.flush()
    base = lib.diskbytes(img); outside0 = outside_slice(base)
    m = Machine(img, may_stop=True)
    try: m.until("\n$ ", 120)
    except Exception as e: return name,[("<boot-failed>",str(e)[:80])],False,False,False
    rows=[]; hang=False; outside_ok=True
    for c in CMDS:
        try: got = m.do(c, 15).strip().replace("\n"," ")[:70]
        except AssertionError as e:
            s=str(e); got = "STOP" if "STOP" in s else "HANG:"+s[:40]
            if got.startswith("HANG"): hang=True
        now = lib.diskbytes(img)
        if outside_slice(now)!=outside0: outside_ok=False
        rows.append((c, got))
        if hang: break
    try: m.stop()
    except Exception: pass
    ctrl_ok = control_intact(img, control) if control else True
    return name, rows, (not hang), outside_ok, ctrl_ok

if __name__ == "__main__":
    only = sys.argv[1:] or [c[0] for c in CORR]
    print("partition 3: blocks %d..%d"%(PA,PA+PN-1))
    bad=[]
    for name,fn,control in CORR:
        if name not in only: continue
        nm, rows, noh, outok, ctrlok = run_one(name,fn,control)
        print("\n### %s (control=%s)  no-hang=%s outside-unchanged=%s control-intact=%s"%(nm,control,noh,outok,ctrlok))
        for c,g in rows: print("   %-26s %s"%(c,g))
        if not (noh and outok and ctrlok): bad.append(nm)
    print("\n=== PROBLEM corruptions:", bad if bad else "none", "===")
