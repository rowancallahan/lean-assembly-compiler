import sys, os, tempfile, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine
t=tempfile.mkdtemp()
evil=lib.build_c(t+"/EVIL", lib.GUEST+"/hostile.c","gcc")
img=t+"/d.img"
lib.make_disk(img, {"EVIL":evil}, read=[(0,disk.BLOCKS)], write=[(83968,disk.BLOCKS-83968)])
with open(img,"r+b") as f: f.seek(86016*512); f.write(b"SECRET33"*64*8); f.seek(88064*512); f.write(b"NOBODYS!"*64)
want=lib.diskbytes(img)
m=Machine(img, may_stop=True); m.until("\n$ ",120)
out={}; bad=[]; chg=[]
for n in range(256):
    try: got=m.do("r:2 w:2 EVIL int %d"%n, 20).strip().split("\n")[-1][:40]
    except AssertionError as e: got="STOP" if "STOP" in str(e) else "HANG:"+str(e)[:60]
    out.setdefault(got,[]).append(n)
    if lib.diskbytes(img)!=want: chg.append(n); want=lib.diskbytes(img)
m.stop()
print("=== int 0..255 outcomes ===")
for k,v in sorted(out.items(), key=lambda x:-len(x[1])):
    def rng(l):
        r=[];s=l[0];p=l[0]
        for x in l[1:]+[None]:
            if x==p+1: p=x; continue
            r.append(str(s) if s==p else "%d-%d"%(s,p)); s=p=x
        return ",".join(r)
    print("  [%3d] %-42s n=%s"%(len(v),k,rng(v)))
print("disk-change ints:", chg if chg else "none")
