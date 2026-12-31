"""both.py DIR: DIR holds nr (nanorun) and, for each program, RISC-V code NAME.bin and its input NAME.in (as weird.py leaves them).
The same programs on two machines: the code is translated to x86-64 and run natively (shim_x86). Status, output length and output
must agree, and for the first 12 also the least work size (in words of 8 bytes) that does not end with -1. x86-64 hosts only."""
import sys,os,subprocess,re,glob,concurrent.futures as cf
G=os.path.abspath(os.path.dirname(os.path.abspath(__file__))+"/../../..")+"/"; V=G+"Testing/nano/v2self/"; R=V+"run/"; os.chdir(sys.argv[1])
def patch(src,dst,pairs):
    s=open(src).read()
    for a,b in pairs: assert a in s,a; s=s.replace(a,b)
    open(dst+".c","w").write(s); subprocess.run(["cc","-O2","-o",dst,dst+".c"],check=True)
patch(R+"nanorun.c","nrb",[('#include "accepted.h"',f'#include "{R}accepted.h"'),("(argc == 5 ? strtoull(argv[4], 0, 10) : 512) << 20","strtoull(argv[4], 0, 10)")])
patch(R+"shim/shim_x86.c","sx",[('#include "../accepted.h"',f'#include "{R}accepted.h"'),("static const unsigned long WORK = 0xC0000000UL - 0x8A000000UL;","static unsigned long WORK;"),("FILE *f = argc == 2","WORK = argc == 3 ? strtoull(argv[2], 0, 10) : 0; FILE *f = argc == 3")])
subprocess.run(["python3",V+"native_x86/build_jx86.py"],check=True)
subprocess.run(["./nr",V+"B2.bin",V+"native_x86/jx86_input.txt","jx86.code","1024"],check=True,capture_output=True)
def rv(b,w):
    open(b+".o1","wb").close(); r=subprocess.run(["./nrb",b,b[:-4]+".in",b+".o1",str(w)],capture_output=True,text=True)
    m=re.search(r"a0 = (-?\d+) .*a1 = (\d+)",r.stderr); assert m,(b,r.stderr); return int(m[1]),int(m[2]),open(b+".o1","rb").read()
def x86(b,w):
    r=subprocess.run(["./sx",b+".x",str(w)],stdin=open(b[:-4]+".in","rb"),capture_output=True)
    m=re.search(rb"status (-?\d+), (\d+) output",r.stderr); assert m,(b,r.stderr); return int(m[1]),int(m[2]),r.stdout
def least(f,b):
    lo,hi=2,(256<<20)//8
    if f(b,hi*8)[0]==-1: return None
    while lo<hi:
        md=(lo+hi)//2
        if f(b,md*8)[0]==-1: lo=md+1
        else: hi=md
    return lo*8
def one(t):
    k,b=t; subprocess.run(["./nr","jx86.code",b,b+".x"],check=True,capture_output=True)
    a,c=rv(b,256<<20),x86(b,256<<20)
    if a!=c: return f"{b}: RISC-V {a[:2]}, x86-64 {c[:2]}"
    if k<12 and least(rv,b)!=least(x86,b): return f"{b}: least memory differs: {least(rv,b)}, {least(x86,b)}"
bs=sorted(b for b in glob.glob("*.bin") if os.path.getsize(b) and os.path.exists(b[:-4]+".in"))
assert bs
with cf.ThreadPoolExecutor(4) as e: bad=[r for r in e.map(one,enumerate(bs)) if r]
print(f"two machines: {len(bs)} programs on RISC-V and x86-64, {len(bad)} differ"); assert not bad,bad
