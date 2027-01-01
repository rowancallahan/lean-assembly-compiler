#!/usr/bin/env python3
"""corpus.py VIEWER DIR OUT -- first page of every PDF in DIR: does it open,
what is named as not drawn, and how far is it from pdftoppm's picture (mean
grey difference 0..1 at 100 dpi-sized pictures).  Writes a table to OUT."""
import collections, os, shutil, subprocess, sys, tempfile
import numpy as np
from PIL import Image

viewer, src, out = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3]
rows, notes = [], collections.Counter()
work = tempfile.mkdtemp(prefix="corpus-")
names = sorted(n for n in os.listdir(src) if n.endswith(".pdf"))
assert names
for name in names:
    path = os.path.join(work, name)
    shutil.copy(os.path.join(src, name), path)
    subprocess.run(["pdftoppm", "-r", "100", "-png", "-singlefile", path, path + ".ref"],
                   capture_output=True, timeout=120)
    ref = Image.open(path + ".ref.png").convert("L")
    w, h = ref.size
    r = subprocess.run([viewer, path, "1", str(w), str(h)], capture_output=True, timeout=120)
    assert r.returncode in (0, 1), (name, r.returncode, r.stderr[:2000])
    nd = [l for l in r.stdout.decode(errors="replace").splitlines() if l.startswith("not drawn: ")]
    items = nd[0][11:].split(", ") if nd else []
    notes.update(i.split(":")[0] for i in items)
    ours = Image.open(f"{path}.p1.{w}x{h}.png").convert("L")
    a, b = np.asarray(ours, float), np.asarray(ref, float)
    diff = np.abs(a - b).mean() / 255
    ink, ink_ref = (a < 250).mean(), (b < 250).mean()
    opens = r.returncode == 0 and not (ink < 0.001 < ink_ref)
    rows.append((name, opens, diff, ", ".join(items), w, h))
with open(out, "w") as f:
    n = len(rows)
    f.write(f"# The viewer on {n} PDFs of TeX Live (testdata/fetch_corpus50.sh), first page\n\n")
    f.write(f"Opens (a page with something on it): {sum(r[1] for r in rows)} of {n}.\n")
    f.write(f"Mean grey difference from pdftoppm at 100 dpi under 0.01: "
            f"{sum(r[2] < 0.01 for r in rows)}, under 0.03: {sum(r[2] < 0.03 for r in rows)}, "
            f"under 0.10: {sum(r[2] < 0.10 for r in rows)}.\n\n")
    f.write("Named as not drawn (files): " + ", ".join(f"{k} {v}" for k, v in notes.most_common()) + ".\n\n")
    f.write("| file | opens | difference | not drawn |\n|---|---|---|---|\n")
    for name, opens, diff, items, w, h in sorted(rows, key=lambda r: -r[2]):
        f.write(f"| {name} | {'yes' if opens else 'NO'} | {diff:.3f} | {items} |\n")
print(open(out).read()[:4000])
print("work", work)
