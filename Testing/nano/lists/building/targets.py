#!/usr/bin/env python3
"""targets.py FREE W N SEED: gen.py's and pairs.py's programs (pairs.py has run in W: W/N.lean) compiled for ARM and x86-64, run natively or under qemu, against the RISC-V code (which machine.py and pairs.py compare with Lean).
The code comes from the translators behind B2.bin: arm/rv2arm.lean, native_x86/JX86.  Output and end (0 and 1: right end; -12 out of memory; -105 too much output) must be the same.  UNPROVEN test glue."""
import collections,glob,os,re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
FREE,W,N,SEED=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); import gen; from gen import both
V=both.R+"/Testing/nano/v2self"; T=[open(f).read() for f in sorted(glob.glob(W+"/[0-9]*.lean"))]; assert len(T)>300,"pairs.py has not run in W"
O=W+"/targets"; os.makedirs(O,exist_ok=True); sh=lambda *a:subprocess.run(a,check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); QA=["qemu-aarch64",O+"/sa"]
sh("cc","-O2",V+"/run/shim/shim_x86.c","-o",O+"/sx"); sh("aarch64-linux-gnu-gcc","-O2","-static",V+"/run/shim/shim_arm.c","-o",O+"/sa"); sh("python3",V+"/native_x86/build_jx86.py")
def nr(code,inp,out):
    if os.path.exists(out): os.remove(out)
    e=subprocess.run([FREE+"/nanorun",code,inp,out,"1024"],capture_output=True,text=True).stderr; m=re.search(r"a0 = (-?\d+)",e); assert m,e; return m[1],open(out,"rb").read() if m[1] in "01" else b""
def nat(cmd,data):
    p=subprocess.run(cmd,input=data,capture_output=True); m=re.search(rb"status (-?\d+), ",p.stderr); assert m,(cmd,p.stderr[-200:]); return m[1].decode(),p.stdout if m[1] in (b"0",b"1") else b""
assert nr(V+"/B2.bin",V+"/native_x86/jx86_input.txt",O+"/jx.bin")[0]=="0"
def one(it):
    i,t=it; c=subprocess.run([FREE+"/new"],input=t.encode(),capture_output=True,check=True).stdout
    if not c: return None
    f=f"{O}/{i}"; open(f+".rv","wb").write(c); s,x=nr(O+"/jx.bin",f+".rv",f+".x86"); assert s=="0" and x
    s,a=nat(QA+[V+"/arm/rv2arm_arm.bin"],bytes(4)+c); assert s=="0" and len(a)==4*len(c),"more than one piece"; open(f+".arm","wb").write(a); r=[]
    for k,inp in enumerate(both.INP):
        open(f+".in","wb").write(bytes(inp)); w=nr(f+".rv",f+".in",f+".out")
        for n,cmd in (("x86-64",[O+"/sx",f+".x86"]),("ARM",QA+[f+".arm"])):
            g=nat(cmd,bytes(inp)); r.append((n,g==w,w[0])); g==w or print("DIFFERENT",n,f,inp,g,w)
    return r
T+=gen.cases()[1]+gen.programs(N,SEED); C=collections.Counter()
with ThreadPoolExecutor(4) as e: A=list(e.map(one,enumerate(T)))
for r in A:
    for n,ok,w in r or []: C[(n,"same" if ok else "DIFFERENT","end "+w)]+=1
bad=sum(v for k,v in C.items() if k[1]!="same"); print(f"building, ARM and x86-64: {sum(r is not None for r in A)} programs, {len(both.INP)} inputs each:",dict(C),"different",bad); assert sum(r is not None for r in A)>400; sys.exit(1 if bad else 0)
