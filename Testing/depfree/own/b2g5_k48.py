# b2g5_k48.py W B2 : nk (NK_FILES) + k48 (KnotB's nkG5 region) through a G5-capable B2; with FAIL, bisect k48's op arms.
import re,subprocess,sys,os
W,B2=sys.argv[1:3]
R=os.path.abspath(os.path.join(os.path.dirname(__file__),'../../..'))
t=open(W+'/nk_src.lean').read(); i=t.index('def m (x')
k=open(R+'/bridge/Depfree/KnotB.lean').read()
g=k[k.index('-- nkG5:begin\n')+14:k.index('-- nkG5:end')]
M='def m (x : List UInt8) : List UInt8 := put [] 0\n'
def clean(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S)
    return '\n'.join(l for l in t.split('\n') if not l.strip().startswith('--') and l.strip()!='')+'\n'
def run(txt):
    open(W+'/pre.lean','w').write(clean(txt))
    r=subprocess.run(['qemu-riscv64',W+'/shim_rv',B2],stdin=open(W+'/pre.lean','rb'),capture_output=True)
    return 'status 0' in r.stderr.decode()
if run(t[:i]+g+M): print('PASS b2(G5) compiles nk + k48'); sys.exit(0)
L=g.split('\n')
st=[j for j,l in enumerate(L) if re.match(r'    (else )?if op == \d+ then',l)]
end=[j for j,l in enumerate(L) if l.startswith('    else (mt, s, ht, na, 18446744073709551615)')][-1]
bad=[]
for a,b in zip(st,st[1:]+[end]):
    arm=L[a:b]; arm[0]=arm[0] if arm[0].startswith('    else') else '    else '+arm[0].strip()
    if not run(t[:i]+'\n'.join(L[:st[0]]+arm+L[end:])+M): bad.append(re.search(r'op == (\d+)',L[a]).group(1))
print('FAIL b2(G5) rejects nk + k48; rejected op arms:',' '.join(bad) or '(shared part)'); sys.exit(1)
