# Feed every top-level def/abbrev of con-leche's runtime dirs to B2 (via nanorun), standalone + a dummy `m`.
import os, re, subprocess, sys, collections
CL, B2, NR, T = sys.argv[1:5]
dirs = ["Kernel", "Cached", "Frontend", "Driver", "Term", "Rules"]
start = re.compile(r"^(@\[[^\]]*\]\s*)?((private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*(def|abbrev|theorem|lemma|instance|structure|inductive|class|opaque|axiom|example)\b")
res = collections.Counter(); acc = []
tot_files = 0; whole_acc = 0
for d in dirs:
    for root, _, fs in os.walk(f"{CL}/ConLeche/{d}"):
        for f in sorted(fs):
            if not f.endswith(".lean"): continue
            p = f"{root}/{f}"; t = open(p).read(); tot_files += 1
            # whole file, as is
            open(f"{T}/w.src", "w").write(t)
            subprocess.run([NR, B2, f"{T}/w.src", f"{T}/w.bin"], capture_output=True)
            if os.path.getsize(f"{T}/w.bin") > 0: whole_acc += 1
            t = re.sub(r"/-.*?-/", "", t, flags=re.S)
            t = "\n".join(l.split("--")[0].rstrip() for l in t.split("\n"))
            chunks, cur = [], None
            for l in t.split("\n"):
                if start.match(l) or (l and not l[0].isspace()):
                    if cur: chunks.append(cur)
                    cur = [l] if start.match(l) else None
                elif cur is not None: cur.append(l)
            if cur: chunks.append(cur)
            for c in chunks:
                kw = start.match(c[0]).group(4)
                if kw not in ("def", "abbrev"): continue
                src = re.sub(r"^(@\[[^\]]*\]\s*)?((private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*", "", "\n".join(c).strip())
                src = src.replace("abbrev ", "def ", 1)
                open(f"{T}/c.src", "w").write(src + "\n\ndef m (x : List UInt8) : List UInt8 := put [] 0\n")
                subprocess.run([NR, B2, f"{T}/c.src", f"{T}/c.bin"], capture_output=True)
                ok = os.path.getsize(f"{T}/c.bin") > 0
                res[(d, ok)] += 1
                if ok: acc.append(f"{p[len(CL)+1:]}: {c[0][:90]}")
print("files:", tot_files, "whole files accepted as is:", whole_acc)
for d in dirs: print(d, "defs accepted", res[(d, True)], "rejected", res[(d, False)])
print("\n".join(acc))
