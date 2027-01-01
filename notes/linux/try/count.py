# SPDX-License-Identifier: GPL-2.0-only
# count.py ELF..: byte pairs 0F 05 in executable segments, against the instructions objdump finds. python3 -I count.py FILE..
import subprocess,struct,sys,re
for f in sys.argv[1:]:
    d=open(f,'rb').read()
    off,=struct.unpack_from('<Q',d,32); es,n=struct.unpack_from('<HH',d,54)
    raw=0; 
    for i in range(n):
        t,fl,o,va,pa,fs,ms,al=struct.unpack_from('<IIQQQQQQ',d,off+i*es)
        if t==1 and fl&1: raw+=len(re.findall(b'\x0f\x05',d[o:o+fs]))
    dis=subprocess.run(['objdump','-d','--no-show-raw-insn',f],capture_output=True,text=True,check=True).stdout
    c=lambda m:len(re.findall(r'\t'+m+r'\b',dis))
    print(f.split('/')[-1],'0F05 in code',raw,'syscall',c('syscall'),'cpuid',c('cpuid'),'rdtsc',c('rdtsc'),'int80',len(re.findall(r'\tint +\$0x80',dis)),'fs:',dis.count('%fs:'))
