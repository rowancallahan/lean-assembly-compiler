#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
# files_groups.py FILES_RUN DIR: which writes of files/Change.lean share their 8 blocks (4096 bytes) with blocks that something needs? On images made in DIR, with clusters of 512 and of 4096 bytes, and of 4096 prepared by files/workspace.py: there no write may lie beside the first sector, and new content beside nothing in use. Counted from the first block of the workspace
import subprocess,struct,sys,os
R,W=sys.argv[1],sys.argv[2]
def sh(*a): subprocess.run(a,check=True,stdout=subprocess.DEVNULL)
def run(img,op,p,d):
    o=W+'/out'; r=subprocess.run([R],input=f'{op} {img} {p} {d} {o}\n',text=True,capture_output=True,check=True).stdout.strip(); assert r=='ok',(op,p,r)
    b=open(o,'rb').read(); i=0; g=[[]]
    while i<len(b):
        if b[i]==0: g.append([]); i+=1
        else: assert b[i]==1; g[-1].append((int.from_bytes(b[i+1:i+5],'little'),b[i+5:i+517])); i+=517
    assert not g[-1]; return g[:-1]
for spc,ready in ((1,0),(8,0),(8,1)):
    img=W+'/d.img'
    if os.path.exists(img): os.remove(img)
    sh('truncate','-s',str(512*(66000 if spc==1 else 131072)),img); sh('mkfs.fat','-F','32','-s',str(spc),img) if spc==8 else sh('mkfs.fat','-F','32','-s','1','-a',img)
    for n,k in (('OLD.TXT',9000),('B.TXT',700),('C.TXT',5000)):
        open(W+'/f','wb').write(os.urandom(k)); sh('mcopy','-i',img,W+'/f','::'+n)
    if ready: sh(os.path.dirname(os.path.abspath(__file__))+'/../files/workspace.py',img)      # after mcopy: it writes a number again
    D=bytearray(open(img,'rb').read())
    res,nf=struct.unpack_from('<H',D,14)[0],D[16]; fl=struct.unpack_from('<I',D,36)[0]; top=struct.unpack_from('<I',D,32)[0]
    data=res+nf*fl; print('prepared' if ready else 'as made','cluster',spc*512,'reserved',res,'table 1 at',res,'long',fl,'data at',data,'data mod 8 =',data%8)
    def kind(s):
        if s==0: return 'first sector'
        if s<res: return 'reserved'
        if s<data: return 'table %d'%((s-res)//fl+1)
        c=(s-data)//spc+2; v=struct.unpack_from('<I',D,res*512+4*c)[0]&0xfffffff
        return 'free' if v==0 else 'directory' if c==2 else 'file'
    open(W+'/new','wb').write(b'x'*9000)
    for op,p,d in (('write','OLD.TXT',W+'/new'),('write','NEW.TXT',W+'/new'),('append','B.TXT',W+'/new'),('delete','C.TXT','-'),('rename','C.TXT','E.TXT'),('mkdir','SUB','-')):
        for n,g in enumerate(run(img,op,p,d)):
            own={s for s,_ in g}; out={}
            for s in own:
                near={kind(t) for t in range(s//8*8,s//8*8+8) if t not in own}-{'free'}
                k=(kind(s) if kind(s)!='free' else 'new content', ', '.join(sorted(near)) or 'nothing in use'); out[k]=out.get(k,0)+1
            assert not ready or not any('first sector' in b or a=='reserved' or (a=='new content' and b!='nothing in use') for a,b in out), out
            print(' ',op,p,'group',n+1,'; '.join(f'{v}x {a} beside [{b}]' for (a,b),v in out.items()))
