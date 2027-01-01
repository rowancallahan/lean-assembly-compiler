#!/usr/bin/env python3
"""inputsize.py WORKDIR: the longest input is chosen for each run, and the compiler refuses a program text of more than 1 MiB.  On RISC-V and ARM (qemu-user) and x86-64 (native), side by side:
1. two programs (a checksum over all bytes, a copy) on 0, 1, 2^20, 2^20 + 1 and 2^24 bytes give Python's answer;  2. a runner that is not told of a longer input stops at 2^20 + 1 bytes;
3. the compiler itself: a text of exactly 2^20 bytes gives the code of the short text, one of 2^20 + 1 and of 2^22 bytes is refused (exit 4, no output).  UNPROVEN test glue; about one minute."""
import os,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
V=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True); D=V+"/run/shim/"
SUM="""def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, a => a
  | n + 1, x, i, a => f n x (i + 1) (a * 31 + rd x i + 1)
def m (x : List UInt8) : List UInt8 :=
  let h := f (len' x) x 0 7
  put (put (put (put [] h) (h >>> 8)) (h >>> 16)) (h >>> 40)
"""
COPY="""def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => g n x (i + 1) (put o (rd x i ^^^ 90))
def m (x : List UInt8) : List UInt8 := g (len' x) x 0 []
"""
def want(p,x):
    if p==COPY: return x.translate(bytes(i^90 for i in range(256)))
    h=7
    for b in x: h=(h*31+b+1)&(2**64-1)
    return bytes([h&255,h>>8&255,h>>16&255,h>>40&255])
def sh(*c,i=None): return subprocess.run(c,input=i,capture_output=True)
def ok(r): assert r.returncode==0,r.stderr[-400:]; return r.stdout
ok(sh("riscv64-linux-gnu-gcc","-O2","-static",D+"shim_rv.c","-o",W+"/rv")); ok(sh("aarch64-linux-gnu-gcc","-O2","-static",D+"shim_arm.c","-o",W+"/arm")); ok(sh("cc","-O2",D+"shim_x86.c","-o",W+"/x86"))
RUN={"RISC-V":["qemu-riscv64",W+"/rv"],"ARM":["qemu-aarch64",W+"/arm"],"x86-64":[W+"/x86"]}
def run(m,code,x,*a): return sh(*RUN[m],code,*map(str,a),i=x)
def save(n,b): open(f"{W}/{n}","wb").write(b); return f"{W}/{n}"
B={"RISC-V":V+"/B2.bin","ARM":V+"/arm/B2_arm.bin"}
ok(sh(sys.executable,V+"/native_x86/build_jx86.py")); jx=save("jx86_rv.bin",ok(run("RISC-V",B["RISC-V"],open(V+"/native_x86/jx86_input.txt","rb").read())))
B["x86-64"]=save("B2_x86.bin",ok(run("RISC-V",jx,open(V+"/B2.bin","rb").read())))
def arm(rv): return ok(subprocess.run([V+"/arm/rv2arm.sh",rv],env=dict(os.environ,RUN=f"qemu-riscv64 {W}/rv {V}/arm/rv2arm_rv.bin"),capture_output=True))
code={}
for n,p in (("sum",SUM),("copy",COPY)):
    rv=save(n+".RISC-V",ok(run("RISC-V",B["RISC-V"],p.encode()))); save(n+".ARM",arm(rv)); save(n+".x86-64",ok(run("RISC-V",jx,open(rv,"rb").read()))); code[n]=open(rv,"rb").read()
SIZES=[0,1,2**20,2**20+1,2**24]; big=os.urandom(2**24); WANT={(n,k):want(p,big[:k]) for n,p in (("sum",SUM),("copy",COPY)) for k in SIZES}
def prog(a):
    m,n,k=a; r=run(m,f"{W}/{n}.{m}",big[:k],max(k,1)); assert (r.returncode,r.stdout)==(0,WANT[n,k]),(m,n,k,r.returncode,r.stderr[-200:],len(r.stdout)); return 1
def closed(m): r=run(m,f"{W}/sum.{m}",big[:2**20+1]); assert r.returncode==2 and not r.stdout,(m,r.returncode); return 1
def comp(a):
    m,k=a; t=SUM.encode(); t+=b"\n"*(k-len(t)); assert len(t)==k; r=run(m,B[m],t,k)
    if k<=2**20: assert r.returncode==0 and r.stdout==code["sum"],(m,k,r.returncode,len(r.stdout),r.stderr[-200:])
    else: assert r.returncode==4 and not r.stdout,(m,k,r.returncode,len(r.stdout))
    return 1
with ThreadPoolExecutor(3) as e:
    a=list(e.map(prog,[(m,n,k) for k in SIZES for n in ("sum","copy") for m in RUN])); b=list(e.map(closed,RUN)); c=list(e.map(comp,[(m,k) for k in (2**20,2**20+1,2**22) for m in RUN]))
print(f"inputsize: {len(a)} runs of programs up to 16 MiB of input right, {len(b)} runners stop a longer input than they were told, {len(c)} texts around 1 MiB compiled or refused as they should")
