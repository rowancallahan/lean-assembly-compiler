import re,glob,sys
for f in glob.glob(sys.argv[1]+"/*.lean"):
    t=open(f).read(); u=re.sub(r"\b(then|else)\n(\s*)\(pure ",r"\1 do\n\2(pure ",t).replace("| .Ok () => (pure ())\n  | .Err () => assert false \"memory write","| .Ok _ => (pure ())\n  | .Err () => assert false \"memory write")
    if u!=t: open(f,"w").write(u); print(f.split("/")[-1],end=" ")
