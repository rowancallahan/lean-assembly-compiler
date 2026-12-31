#!/usr/bin/env python3
"""handpairs.py W: programs with the new list forms AND a routine written by hand (memory/byhand/with.lean, Testing/notes/MEMORY_INTERFACE.md), against Lean, on RISC-V (nanorun), ARM (qemu) and x86-64.
The building stage writes helper defs in front of the program, so a routine must still find its def.  Needs, in Main/: lake build Nano.Tests.ByHand.Swap Nano.Tests.ByHand.Own Nano.Tests.ByHand.App Nano.Run.ArmRA3.  UNPROVEN test glue."""
import collections,os,re,subprocess,sys; W=os.path.abspath(sys.argv[1]); os.makedirs(W,exist_ok=True); import gen; from gen import both
R=both.R; V=R+"/Testing/nano/v2self"; BH=R+"/Testing/nano/memory/byhand"; sh=lambda *a,**k:subprocess.run(a,check=True,capture_output=True,text=True,**k).stdout
sh("cc","-O2",V+"/run/nanorun.c","-o",W+"/nanorun"); sh("cc","-O2",V+"/run/shim/shim_x86.c","-o",W+"/sx"); sh("aarch64-linux-gnu-gcc","-O2","-static",V+"/run/shim/shim_arm.c","-o",W+"/sa"); sh("python3",V+"/native_x86/build_jx86.py")
A=open(BH+"/programs/all.nano").read(); D=dict(re.findall(r"(?ms)^(?=def (\w+))(.*?)(?=^def |\Z)",A)); assert {"swap01","dot2","app"}<=set(D)
G={"dot":("dot2",D["dot2"],"dot2 q 3 5 7"),   # table: the def, its text, a value of it
   "app":("app",D["app"],"bget (app 9 bnew (bpush bnew q) (bpush bnew 5) 1) 0 + bsize (app 9 bnew (bpush bnew q) (bpush bnew 5) 0)"),
   "all":("swap01",D["swap01"]+D["dot2"]+D["app"],"bget (swap01 (app 9 bnew (bpush bnew q) (bpush bnew 5) 0)) 0 + dot2 q 1 1 q")}
TA="def f : List UInt8 → UInt64 → List UInt8\n  | [], q => %s\n  | b :: t, q => %s\n"; PL="def f (x : List UInt8) (q : UInt64) : List UInt8 :=\n  %s\n"; M="def m (x : List UInt8) : List UInt8 := f x 77\n"
F=[TA%("[]","({E}).toUInt8 :: b :: f t q"),TA%("[({E}).toUInt8]","let c := {E};\n    c.toUInt8 :: f t c"),TA%("[]","if {E} < 300 then b :: f t q else f t q ++ [b]"),TA%("[({E}).toUInt8]","if b.toUInt64 == ({E}) &&& 255 then t else f t q"),
   PL%"[({E}).toUInt8, 10] ++ x",PL%"let y := x ++ [({E}).toUInt8];\n  y ++ x",PL%"if {E} < 300 then x else 3 :: x","def g (q : UInt64) : List UInt8 := [({E}).toUInt8]\n"+PL%"x ++ g q ++ g (q + 1)",
   "def g : Nat → UInt64 → List UInt8\n  | 0, q => []\n  | n + 1, q => ({E}).toUInt8 :: g n (q + 1)\n"+PL%"g 3 q ++ x"]
N=[];T=[]
for t,(n,d,e) in G.items():
    for i,f in enumerate(F):
        f=f.replace("{E}",e)
        for w,s in (("before",d+f+M),("between","def z (a : UInt64) : List UInt8 := a.toUInt8 :: []\n"+d+f+M.replace("f x 77","z 5 ++ f x 77"))): N.append((t,i,w)); T.append(s)
L=both.lean(W,T); assert all(b is not None for b,_ in L),[(n,e) for n,(b,e) in zip(N,L) if b is None][:3]
for i,t in enumerate(T): open(f"{W}/{i}.nano","w").write(t)
def comp(target,tab):
    a=[x for i,(t,_,_) in enumerate(N) for x in (t if tab else "none",f"{W}/{i}.nano",f"{W}/{i}.{target}{tab:d}")]
    o=sh("lake","env","lean","--run",BH+"/with.lean",target,*a,cwd=R+"/Main").splitlines(); assert len(o)==len(T),o; bad=[(n,x) for n,x in zip(N,o) if not x.endswith(" bytes")]; assert not bad,bad[:5]
for target in ("rv","arm"): comp(target,True); comp(target,False)
def end(cmd,data=b""):
    p=subprocess.run(cmd,input=data,capture_output=True); m=re.search(rb"(?:a0 = |status )(-?\\d+)".replace(b"\\\\",b"\\"),p.stderr); assert m,p.stderr[-200:]; return m[1].decode(),p.stdout
def rv(code,inp,out):
    if os.path.exists(out): os.remove(out)
    s,_=end([W+"/nanorun",code,inp,out,"1024"]); return s,open(out,"rb").read() if s in "01" else b""
assert rv(V+"/B2.bin",V+"/native_x86/jx86_input.txt",W+"/jx.bin")[0]=="0"; C=collections.Counter()
for i,(n,(b,_)) in enumerate(zip(N,L)):
    r1,r0=(open(f"{W}/{i}.rv{k}","rb").read() for k in "10"); assert r1!=r0,("the routine is not in the code",n); C["RISC-V code = B2.bin's without a table"]+=rv(V+"/B2.bin",f"{W}/{i}.nano",W+"/b2")[1]==r0
    assert rv(W+"/jx.bin",f"{W}/{i}.rv1",f"{W}/{i}.x86")[0]=="0"
    for k,inp in enumerate(both.INP):
        open(W+"/in","wb").write(bytes(inp)); want=b.split(";")[k]
        for g,(s,o) in (("RISC-V",rv(f"{W}/{i}.rv1",W+"/in",W+"/out")),("RISC-V, no routine",rv(f"{W}/{i}.rv0",W+"/in",W+"/out")),("ARM",end(["qemu-aarch64",W+"/sa",f"{W}/{i}.arm1"],bytes(inp))),("x86-64",end([W+"/sx",f"{W}/{i}.x86"],bytes(inp)))):
            ok=s in ("0","1") and " ".join(map(str,o))==want; C[g+(": right" if ok else ": WRONG")]+=1; ok or print("WRONG",g,n,inp,s,o[:40],want[:60])
bad=sum(v for k,v in C.items() if "WRONG" in k); same=C["RISC-V code = B2.bin's without a table"]
print("building, routines by hand:",len(T),"programs",dict(C),"bad",bad); assert same==len(T); sys.exit(1 if bad else 0)
