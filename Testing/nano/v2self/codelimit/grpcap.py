#!/usr/bin/env python3
"""grpcap.py WORK VARIANT...: calls with 1 to 249 operands (constants, locals, some expressions), around the 240-word limit of a group (Gen's g78):
WORK/base and each variant (proto2.sh) = a Python model, as x86-64 code on 3 inputs."""
import subprocess,random,sys,tempfile
W=sys.argv[1]; VS=['base']+sys.argv[2:]; T=tempfile.mkdtemp()+'/c'
def x(code,inp):
    r=subprocess.run([W+'/shim_x86',code],input=inp,capture_output=True); return r.stderr.split(b'status ')[1].split(b',')[0], r.stdout
R=random.Random(5); n=0; acc=0
def body(k):
    return " + ".join(f"a{i} * {2*i+1}" for i in range(k))
def prog(k,kind):
    ps=" ".join(f"a{i}" for i in range(k)); args=[]
    for i in range(k):
        r=R.random()
        args.append(str(R.getrandbits(R.choice([5,20,40,64]))) if r<.45 else R.choice(["u","v","w"]) if r<.95 or kind==0 else f"(u + {i})")
    s=f"def f ({ps} : UInt64) : UInt64 :=\n  {body(k)}\ndef m (x : List UInt8) : List UInt8 :=\n  let u := rd x 0; let v := rd x 1; let w := u * v;\n  let q := f {' '.join(args)};\n  put (put (put [] q) (q >>> 8)) (q >>> 40)\n"
    return s,args
for k in (1,2,3,30,120,200,236,237,238,239,240,241,242,243,244,245,246,247,248,249):
    for kind in (0,1):
        s,args=prog(k,kind); out=[]
        for v in VS:
            rv=x(f'{W}/{v}/S.x86',s.encode())[1]
            if not rv: out.append(None); continue
            open(T,'wb').write(x(f'{W}/{v}/JX.x86',rv)[1])
            out.append([x(T,i) for i in (b'',b'ab',b'\xff\x07')]+[len(rv)])
        assert all((o is None)==(out[0] is None) for o in out),(k,out)
        if out[0] is None: continue
        acc+=1
        assert all(o[:3]==out[0][:3] for o in out),(k,kind)
        for inp,(st,o) in zip((b'',b'ab',b'\xff\x07'),out[0]):
            env=dict(u=inp[0] if len(inp)>0 else 0,v=inp[1] if len(inp)>1 else 0); env['w']=env['u']*env['v']%2**64
            q=sum(eval(a,env)*(2*i+1) for i,a in enumerate(args))%2**64
            assert st==b'0' and o==bytes([q&255,q>>8&255,q>>40&255]),(k,kind,st,o)
print(acc,'programs accepted, all = the model')
