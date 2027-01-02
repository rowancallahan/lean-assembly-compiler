"""NatProg: nanorun against Lean's m on 166 inputs; the product fits below 2^64 or the run must stop with -12 (the list that stops it fills the memory)"""
import subprocess,random,sys,os
os.environ['LEAN_PATH']=os.path.dirname(os.path.abspath(__file__))+'/../trialexport/.lake/build/lib/lean'
sys.path.insert(0,'.'); from run import run
random.seed(5); ins=[bytes(random.randrange(256) for _ in range(random.randrange(0,20))) for _ in range(150)]+[bytes([255]*k) for k in range(12)]+[bytes([2]*k) for k in (62,63,64,65)]
open('/tmp/nattrial_ev.lean','w').write('import NatProg\n'+''.join(f'#eval NatProg.m {list(i)}\n' for i in ins))
r=subprocess.run(['lean','/tmp/nattrial_ev.lean'],capture_output=True,text=True); assert r.returncode==0,r.stdout
w=[bytes(eval(l)) for l in r.stdout.replace(',\n',',').splitlines()]; ok=st=0
for i,x in zip(ins,w):
    p=1
    for b in i: p*=b or 1
    s,n,o=run('NatProg.bin',i)
    if p<2**64: assert s==0 and o==x,(i,s,o,x); ok+=1
    else: assert s==-12 and o is None,(i,s,o); st+=1
print(ok,'equal',st,'stopped')
