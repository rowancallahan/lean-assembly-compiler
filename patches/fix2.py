import re,glob,sys
n=0
for f in glob.glob(sys.argv[1]+"/*.lean"):
    t=open(f).read()
    t2,k=re.subn(r"(then sailThrow) (\(.*\)\n\s*else sailThrow) (\(.*\)\n\s*throw Error\.Exit)",r"\1 (α := Unit) \2 (α := Unit) \3",t); n+=k
    if k: open(f,"w").write(t2)
print(n)
