# compile defs[0:k] + a dummy main with B2 (nanorun); print the first k that is rejected
import subprocess, sys, os
src, B2, NR, T = sys.argv[1:5]
ds = [d for d in open(src).read().split("\n\n") if d.strip() and not d.startswith("def m ")]
for k in range(1, len(ds) + 1):
    open(f"{T}/b.src", "w").write("\n\n".join(ds[:k]) + "\n\ndef m (x : List UInt8) : List UInt8 := put [] 0\n")
    subprocess.run([NR, B2, f"{T}/b.src", f"{T}/b.bin"], capture_output=True)
    if os.path.getsize(f"{T}/b.bin") == 0: print("rejected at def", k, ds[k-1].split()[1]); sys.exit(1)
print("all", len(ds), "defs accepted")
